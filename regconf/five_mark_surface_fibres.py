"""Eliminate to plane models of coordinate fibres of the five-mark surfaces."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
from fractions import Fraction
from itertools import combinations
import json

from five_mark_census import HERE, live_pruning
from five_mark_solve import PHYSICAL, singular
from five_mark_surfaces import blocks, key_string, surfaces
from flint import fmpq
from four_dyadic_model import terms


def vieta_system(bs):
    # Pad quadruples with a zero. A spanning tree of shared parents replaces
    # each non-root equation by the difference divided by the sibling difference.
    padded = [set(b) if len(b)==5 else set(b)|{7} for b in bs]
    used = set()
    result = []
    for i,b in enumerate(bs):
        if i in used:
            continue
        used.add(i)
        todo = [i]
        result.append(("R",b))
        while todo:
            a = padded[todo.pop()]
            for j,c in enumerate(padded):
                if j not in used and len(a&c)==4:
                    s,t = sorted(a^c)
                    result.append(("V",tuple(sorted(a&c)),s,t))
                    used.add(j)
                    todo.append(j)
    return result


def polynomials(key):
    return [PHYSICAL.from_dict(dict(terms(eq))) for eq in vieta_system(blocks(key))]


def claimed(owner):
    with (HERE/"five_mark_surface_claims.tsv").open() as stream:
        return {r["row"] for r in csv.DictReader(stream,delimiter="\t") if r["claimed_by"]==owner}


def code(key, p, fixed, projection=(), saturate=False):
    names = PHYSICAL.names()
    pres = {names[i]:Fraction(v) for i,v in fixed.items()}
    values = {n:fmpq(*v.as_integer_ratio()) for n,v in pres.items()}
    sub = dict(zip(names,PHYSICAL.gens()))|values
    pols = [f.subs(values) for f in polynomials(key)]
    # Eliminate affine variables with constant coefficients before forming the
    # standard basis. Keep both retained coordinates as physical coordinates.
    free = [x for i,x in enumerate(names) if i not in fixed]
    gens = PHYSICAL.gens()
    for n in list(free):
        if n in projection:
            continue
        for f in pols:
            coefficient = f.derivative(n)
            if coefficient and coefficient.is_constant():
                z = f.subs({n:0})/(-coefficient.leading_coefficient())
                substitution = [z if a==n else h for a,h in zip(names,gens)]
                pols = [h.compose(*substitution) for h in pols if h is not f]
                sub = {a:h.compose(*substitution) if hasattr(h,"compose") else h for a,h in sub.items()}
                free.remove(n)
                break
    guards = [sub[n] for n in names if n not in pres]
    for a,b in combinations(sub.values(),2):
        for g in (a-b,1+a*b):
            if not isinstance(g,fmpq) or not g:
                guards.append(g)
    # Project by a block order so the same basis gives the fibre dimension
    # and the equations in the retained coordinates.
    elim = [n for n in free if n not in projection]
    ordered = elim+list(projection)
    ordspec = f"(dp({len(elim)}),dp({len(projection)}))" if projection and elim else "dp"
    eliminate = ""
    if projection:
        weight = ",".join("1" if n in elim else "0" for n in ordered)
        eliminate = f'''intvec W={weight};
for(int j=1;j<=size(G);j++){{if(deg(G[j],W)==0){{print("@plane "+string(G[j]));}}}}'''
    return f'''
LIB "primdec.lib";
ring R={p},({','.join(ordered)}),{ordspec};
option(redSB);
short=0;
ideal J={','.join(map(str,pols))};
ideal G=slimgb(J);
print("@raw "+string(dim(G)));
{f'for(int j=1;j<=size(ideal({",".join(map(str,guards))}));j++){{ideal GG={",".join(map(str,guards))}; G=sat(G,ideal(GG[j]));}}' if saturate else ''}
print("@dim "+string(dim(G)));
if (dim(G)==0) {{print("@degree "+string(vdim(G)));}}
{eliminate}
print("@done");
quit;
'''


def probe(job):
    key,p,i,value,projection,saturate,budget = job
    record = dict(row=key_string(key),p=p,fixed={str(i):str(value)},
                  projection=projection,saturated=saturate)
    if key in live_pruning():
        return record|dict(status="pruned")
    status,out = singular(code(key,p,{i:value},projection,saturate),budget)
    record.update(status=status)
    if status=="error":
        record["error"] = out[-1500:]
    for line in out.splitlines():
        if line.startswith(("@raw ","@dim ","@degree ")):
            name,value = line[1:].split()
            record[name] = int(value)
        if line.startswith("@plane "):
            record.setdefault("plane",[]).append(line[7:])
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime",type=int,default=1009)
    parser.add_argument("--workers",type=int,default=3,choices=range(1,6))
    parser.add_argument("--budget",type=int,default=25)
    parser.add_argument("--coordinates",type=int,nargs="+",default=[0,1,6])
    parser.add_argument("--saturate",action="store_true")
    parser.add_argument("--owner")
    parser.add_argument("--output",default="five_mark_surface_fibres.jsonl")
    parser.add_argument("rows",nargs="*")
    args = parser.parse_args()
    jobs = []
    for key in surfaces():
        if args.rows and key_string(key) not in args.rows or args.owner and key_string(key) not in claimed(args.owner):
            continue
        count = [sum(i in b for b in blocks(key)) for i in range(7)]
        for i in args.coordinates:
            finalists = sorted((j for j in range(7) if j!=i),key=lambda j:(-count[j],j))[:2]
            projection = tuple(f"x{j}" for j in finalists)
            jobs.append((key,args.prime,i,2,projection,args.saturate,args.budget))
    with (HERE/args.output).open("w") as stream, ProcessPoolExecutor(max_workers=args.workers) as pool:
        for future in as_completed([pool.submit(probe,job) for job in jobs]):
            result = future.result()
            print({k:v for k,v in result.items() if k not in ("plane","error")},flush=True)
            print(json.dumps(result),file=stream,flush=True)


if __name__=="__main__":
    main()
