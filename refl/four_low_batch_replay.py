"""Replay the exact grouped projections, rational lifts and zero simple-pole flags."""
import json
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import numpy as np
from four_height import R, fmpq_mpoly, fmpq_poly, ratroots, factor_fibres
from four_low_batch import H, decode_mask, fits
from four_low_lifts import decode
from four_low_queue import ROOT,ledger_exclusions
from four_piezas_plane import make_chart, make
from four_vector_replay import parse, brute


def read(file):
    return json.loads(file.read_text())


def group_input(raw):
    rows=[]
    blocked=set()
    for line in raw.splitlines():
        fields=line.split()
        if len(fields)==3:
            p,mask,simple=fields
            assert len(mask)==int(p)+1 and simple in ("0","1")
            if simple=="0":blocked.add(int(p))
            rows.append(p+" "+mask)
        else:rows.append(line)
    return "\n".join(rows),blocked


def simple_lift(f,p):
    # At inverse r = p*t, t a unit, only the top two rows contribute modulo p².
    # Enumerate both charts of P1(k,Z/p²) above each root at infinity.
    dk,dr=map(int,f.degrees());cf=f.to_dict();m=p*p
    top=[int(cf.get((i,dr),0))%m for i in range(dk+1)]
    second=[int(cf.get((i,dr-1),0))%p for i in range(dk+1)]
    def val(co,y,m):
        out=0
        for c in reversed(co):out=(out*y+c)%m
        return out
    for A,B,base in [(top,second,range(p)),(top[::-1],second[::-1],[0])]:
        for y in base:
            if val(A,y,p):continue
            coordinates=y+p*np.arange(p,dtype=np.int64)
            a=val(A,coordinates,m)
            b=val(B,y,p)
            # a/p + t*b = 0 for some t in F_p^*.
            can_lift=np.any(a!=0) if b else np.any(a==0)
            if can_lift:return True
    return False


def check_witness(indices,k0,rec,polys):
    from four_decode import equations,regular,pieces,forward
    from four_branch import rank7
    from itertools import combinations
    xs=rec["x"];p=rec["p"]
    r,k,h=forward(list(map(Fraction,xs[1:])))
    def residue(v):return v.numerator*pow(v.denominator,-1,p)%p
    assert tuple(map(residue,(r,k,h)))==(rec["r"],rec["k"],rec["h"])
    assert all(0<x<p for x in xs) and len(set(xs))==7
    assert all(pow(1+x*y,(p-1)//2,p)==1 for x,y in combinations(xs,2))
    for typ,blk in equations(indices):
        v=regular([xs[t] for t in blk]) if typ=="R" else pieces(xs,blk)
        assert v%p==0
    assert rank7(xs,indices,p)
    assert [j for j,f in polys.items() if int(f(rec["k"],rec["r"]))%p==0]==[k0]


def check_box(raw):
    text,blocked=group_input(raw)
    H0,Q=89,147
    expected={(a,b) for a,b in brute(H0,Q,parse(text)) if all(b%p or (b//p)%p==0 for p in blocked)}
    with TemporaryDirectory(dir=ROOT) as td:
        mask=Path(td)/"test.mask";mask.write_text(raw)
        got={tuple(map(int,l.split())) for l in check_output(["./four_vector_sieve",str(H0),str(Q),str(mask)],text=True).splitlines()}
    assert got==expected
    return len(got)


def main():
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"regconf"))
    from four_mark_batch import simple_pole
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--after",type=Path,action="append",default=[])
    parser.add_argument("--summary",type=Path,default=ROOT/"summary.json")
    parser.add_argument('--roster',type=Path,help='check every Piezas row in this saved cohort')
    args=parser.parse_args()
    prior={key for previous in args.after for key in read(previous)["rows"]}
    requested={key for key in read(args.roster) if key.startswith('0,')}-prior if args.roster else None
    x,r=R.gens()
    for c,expected in [(0,False),(5,True)]:
        f=((x*x+1)**2+c)*r+1
        assert simple_lift(f,5)==simple_pole(f,1,5)==expected
    _,X,D=make_chart();tot=Counter();verified=[];boundary=set();fmt=set();sample=None
    all_factors=set();global_factors=set();low=Counter();ordinary_rows=0;ordinary_genera=[];boundary_rows=set()
    for path in sorted(ROOT.glob("*/result.json")):
        d=path.parent;key=d.name
        if key in prior or requested is not None and key not in requested:continue
        indices=tuple(map(int,key.split(",")));res=read(path);model=read(d/"model.json")
        witness_file=d/'piezas_check.json'
        original_witnesses=read(witness_file) if witness_file.exists() else []
        assert res["height"]==H and key==res["row"]==model["row"]
        factors=res["factors"];polys={k:fmpq_mpoly(s,R) for k,s in model["forms"].items()};assert factors.keys()==polys.keys()
        group_keys=[k for g in res["groups"] for k in g]
        assert len(set(group_keys))==len(group_keys)
        global_only={k for k,v in factors.items() if v.get("method") in ("all-height guard and exceptional fibres","all-height rank-zero projection")}
        ledger_only={k for k,v in factors.items() if v.get('method')=='ledger exclusion'}
        if ledger_only:
            proofs=ledger_exclusions(key)
            assert all(set(map(tuple,factors[k]['proofs']))<=set(proofs[k]) for k in ledger_only)
            global_factors.update(ledger_only);tot['factor incidences excluded by ledger']+=len(ledger_only)
            tot['factor incidences covered directly at every height']+=len(ledger_only)
        assert set(group_keys)=={k for k,f in polys.items() if f.degrees()[0]>0 and k not in global_only|ledger_only}
        if global_only:
            assert (d/"geometry.json").exists()
            tot["factor incidences covered directly at every height"]+=len(global_only)
        for k in set(polys)-set(group_keys)-global_only-ledger_only:
            f=polys[k]
            assert not ratroots(fmpq_poly([f.to_dict().get((0,j),0) for j in range(int(f.degrees()[1])+1)]))
            assert factors[k]["rational_projected_roots"]==[]
            tot["vertical factors without rational projection"]+=1
        for i,keys in enumerate(res["groups"]):
            tot["factor incidences covered by the native sieve"]+=len(keys)
            raw=(d/f"group{i}.mask").read_text();text,blocked=group_input(raw);group=decode_mask(text)
            shape=any(len(l.split())==3 for l in raw.splitlines())
            if shape not in fmt:
                check_box(raw);fmt.add(shape)
            if shape and sample is None:sample=raw
            # Reconstruct each survivor from the integer pair emitted by the binary.
            rr=[tuple(map(int,line.split())) for line in (d/f"group{i}.fractions").read_text().splitlines()]
            assert len(set(rr))==len(rr) and all(0<b<=H and abs(a)<=H and gcd(a,b)==1 and fits(a,b,group) for a,b in rr)
            assert all(all(b%p or (b//p)%p==0 for p in blocked) for a,b in rr)
            member=[decode_mask((d/(k+".mask")).read_text()) for k in keys]
            assert all(M.keys()==group.keys() for M in member)
            for p,(m,a,b) in group.items():
                assert a==set.union(*(M[p][1] for M in member)) and b==set.union(*(M[p][2] for M in member))
                for k,M in zip(keys,member):
                    if p in blocked and M[p][2]:
                        assert not simple_lift(polys[k],p),(key,k,p)
                        tot["simple-pole exclusions verified modulo p^2"]+=1
            for k,M in zip(keys,member):
                for p,_,r,_,ids in original_witnesses:
                    if k in ids and p in M and M[p][0]==p:
                        assert r in M[p][1],(key,k,p,r)
                        tot['original marked reductions admitted by factor masks']+=1
                keep="\n".join(f"{a} {b}" for a,b in rr if fits(a,b,M))
                z=factor_fibres(polys[k],H,max(M),keep)
                assert z==factors[k] and not z["vertical"]
                tot.update(z["stats"])
        pairs=set(tuple(q) for z in factors.values() for q in z["pairs"])
        assert [list(v) for v in sorted(pairs)]==res["pairs"]
        if pairs:
            chart=(*make(indices,X,D),X,D)
            tr=[dict(r=r,k=k,h=decode(indices,Fraction(r),Fraction(k),chart)) for r,k in sorted(pairs)]
        else:tr=[]
        assert tr==res["trace"]
        hits=[q for point in tr for q in point["h"] if q.get("ordinary") and q["marks"] and q["squares"]==21]
        assert hits==res["hits"]
        for point in tr:
            for q in point["h"]:
                if q.get("marks") and q["squares"]==21 and not q["ordinary"]:
                    tot["boundary 21/21 traces"]+=1
                    boundary.add(tuple(q["entries"]))
        tot["ordinary 21/21"]+=len(hits);tot["factor incidences"]+=len(factors);tot["groups"]+=len(res["groups"]);tot["pairs"]+=len(pairs)
        all_factors.update(factors)
        if (d/"geometry.json").exists():
            geo=read(d/"geometry.json");assert geo.keys()==factors.keys()
            guarded={k for k,v in geo.items() if k not in ledger_only and 'exceptional' in v and not v['exceptional']['hits']}
            elliptic={k for k,v in geo.items() if k not in ledger_only and 'projection_certificate' in v}
            assert global_only<=guarded|elliptic
            if elliptic:
                from four_piezas_equal_products import proofs
                for k in elliptic:
                    assert geo[k]['projection_certificate']==proofs()[model['forms'][k]]
                    global_factors.add(k)
                tot['rank-zero projection exclusions']+=len(elliptic)
            if guarded:
                from four_low_physical import factor_proof,guard_basis
                from four_low_exceptions import exceptional_fibres
                chart=(*make(indices,X,D),X,D)
                _,num,den,fs,_,_=chart
                guards=guard_basis(X,D,num,den)
            for k,v in geo.items():
                if k in guarded:
                    proof=factor_proof(polys[k],fs,guards,model.get("pairs",{}).get(k))
                    assert len(proof)==len(v["generic_h"])
                    assert all(p["guard"] for p in proof) and all(p["guard"] for p in v["generic_h"])
                    assert exceptional_fibres(k,polys,fs,indices,chart)==v["exceptional"]
                    g=v["genus"];assert g["high"]==g["low"] and g["abs_certificate"]
                    global_factors.add(k);low[g["low"]]+=1
                elif "excluded" in v:global_factors.add(k)
            if (d/"ordinary.json").exists():
                ordinary=read(d/"ordinary.json")
                for k,rec in ordinary.items():check_witness(indices,k,rec,polys)
                tot["ordinary transverse witnesses"]+=len(ordinary)
                ordinary_rows+=bool(ordinary)
                ordinary_genera.extend(geo[k]["genus"]["low"] for k in ordinary if geo[k]["genus"]["exact"] and geo[k]["genus"]["abs_certificate"])
        if any(q.get("marks") and q["squares"]==21 and not q["ordinary"] for point in tr for q in point["h"]):
            boundary_rows.add(key)
        verified.append(key)
    if requested is not None:assert set(verified)==requested,sorted(requested-set(verified))
    if sample:
        # A dense control exercises simple poles, double poles, both parities and signs.
        raw=[]
        for l in sample.splitlines():
            fields=l.split();p=int(fields[0])
            if len(fields)==4:
                m=int(fields[1]);raw.append(f"{p} {m} "+"1"*m+" "+"1"*m)
            else:raw.append(f"{p} "+"1"*(p+1)+" "+str(int(p!=11)))
        assert check_box("\n".join(raw)+"\n")>100
    tot["distinct ordered boundary tuples"]=len(boundary)
    tot["ordered boundary tuples containing zero"]=sum("0" in entries for entries in boundary)
    tot["ordered boundary tuples with repeated entries"]=sum(len(set(entries))<7 for entries in boundary)
    tot["rows"]=len(verified)
    tot["distinct plane factors"]=len(all_factors)
    tot["distinct factors excluded at every height"]=len(global_factors)
    tot["rows with ordinary transverse witness"]=ordinary_rows
    tot["boundary rows"]=len(boundary_rows)
    tot["direct low-genus exclusions by genus (incidences)"]=dict(sorted(low.items()))
    if ordinary_genera:tot["witnessed ordinary genus range"]=[min(ordinary_genera),max(ordinary_genera)]
    print(json.dumps(dict(tot),indent=2))
    args.summary.write_text(json.dumps(dict(totals=tot,rows=verified),indent=1))


if __name__=="__main__":main()

