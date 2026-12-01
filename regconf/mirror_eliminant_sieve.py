"""Second modular test using guard-stripped eliminants for the mirror axes."""

import argparse
import json

from sympy import primerange
from mirror_models import HERE,Models,key_name,target_rows


def allowed_residues(m,row,maxprime):
    p = m.pari
    data = json.loads((HERE/f"mirror_{key_name(row).replace(',', '_')}.json").read_text())
    L,X = map(p,data["projection"])
    Y = p(data["middle_variable"])
    forms = [p(f) for f in data.get("resultant_of",[data.get("plane")])]
    forms = [f/f.content() for f in forms]
    dims = [(int(f.poldegree(X)),int(f.poldegree(Y))) for f in forms]
    for q in reversed(list(primerange(3,maxprime+1))):
        pp = [f*p.Mod(1,q) for f in forms]
        square = {n*n%q for n in range(q)}
        good = {0,q}
        for t in range(1,q//2+1):
            h2 = (1+t*t)%q
            if not h2:
                good.update((t,q-t))
                continue
            if h2 not in square:
                continue
            a = pow(h2,-1,q)
            ff = [f.subst(L,a) for f in pp]
            tests = list(square)
            if q%4==1:
                tests.append(q)
            for x in tests:
                polys = [f.polcoef(dx,X) if x==q else f.subst(X,x)
                         for f,(dx,_) in zip(ff,dims)]
                if q%4==1 and all(f.poldegree(Y)<dy for f,(_,dy) in zip(polys,dims)):
                    good.update((t,q-t))
                    break
                g = p(0)
                for f in polys:
                    g = p.gcd(g,f)
                if not g or (g.poldegree(Y)>0 and any(int(z.lift()) in square for z in p.polrootsmod(g,q))):
                    good.update((t,q-t))
                    break
        yield q,good


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--maxprime", type=int, default=97)
    ap.add_argument("--source", default=HERE/"mirror_axis_997_survivors.txt")
    args = ap.parse_args()
    m = Models()
    with open(args.source) as source:
        entries = [list(map(int,line.split())) for line in source]
    for i,row in enumerate(target_rows()):
        if row[0]==560:
            continue
        before = sum(bool(mask>>i&1) for a,b,mask in entries)
        if not before:
            continue
        tables = list(allowed_residues(m,row,args.maxprime))
        after = 0
        for entry in entries:
            a,b,mask = entry
            if not mask>>i&1:
                continue
            for q,good in tables:
                r = a*pow(b,-1,q)%q if b%q else q
                if r not in good:
                    entry[2] ^= 1<<i
                    break
            else:
                after += 1
        print("ROW",key_name(row),before,after,[len(s) for p,s in tables],flush=True)
    for a,b,mask in entries:
        if mask:
            print(a,b,mask)


if __name__ == "__main__":
    main()
