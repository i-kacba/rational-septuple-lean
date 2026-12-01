"""Test exceptional plane intersections above generically guarded plane factors."""
import json,sys
from itertools import product
from pathlib import Path
from flint import fmpq
from four_height import EXCLUDED,R,fmpq_mpoly,fmpq_poly,load_rows,tag,ratroots,root
from four_piezas_plane import make,make_chart
from four_low_physical import coeffs
from four_low_lifts import decode
from fractions import Fraction

def pol(f,j):return fmpq_poly([f.to_dict().get((0,i) if j==1 else (i,0),0) for i in range(f.degrees()[j]+1)])
def exceptional_fibres(key,Fby,fs,row,chart):
    F=Fby[key]
    # A component contracted to one (k,r) has a free ordinate h.
    # At such a point every coefficient of one first-side factor vanishes.
    other=[(k,v) for k,v in Fby.items() if k!=key]
    for i,side in enumerate(fs[0]):
        v=min((z for z in coeffs(side) if z and z%F),key=lambda z:(sum(z.degrees()),len(z.to_dict())))
        other.append(("common-h-content-"+str(i),v))
    rvals=set();sources={}
    for name,v in other:
        elim=F.resultant(v,"k");assert elim
        roots=ratroots(pol(elim,1))
        sources[name]=list(map(str,sorted(roots)));rvals.update(roots)
    stats=[];affine=0
    for r in sorted(rvals):
        if r in (0,-1,1,Fraction(1,2)):continue
        kpoly=pol(F.subs({"r":fmpq(r.numerator,r.denominator)}),0)
        assert kpoly
        for k in ratroots(kpoly):
            affine+=1
            if k in (0,1):continue
            p=r*r-1;q=(2*r-1)/(r-1)**2
            if p*k==q or not root(1+p*k) or not root(1+q/k):continue
            tr=decode(row,r,k,chart)
            stats.append(dict(r=str(r),k=str(k),trace=tr))
    hits=[t for z in stats for t in z["trace"] if t.get("ordinary") and t["marks"] and t["squares"]==21]
    return dict(candidate_r=sorted(map(str,rvals)),sources=sources,affine_pairs=affine,screened=stats,hits=hits)

def main():
    lookup=load_rows();_,X,D=make_chart();out={}
    proofs=json.load(open("four_low_physical.json"))
    for ky,data in json.load(open("four_low_factors.json")).items():
        assert data["common"] and all(z[1]==0 for z in data["common"])
        proofs.setdefault(ky,{})["59882c3d5bd2bf63"]=[{"guard":["scale"]}]
    if "--remaining" in sys.argv:
        proofs=json.load(open("four_other_physical.json"))
    dest=Path("four_other_exceptions.json" if "--remaining" in sys.argv else "four_low_exceptions.json")
    for ky,by_factor in proofs.items():
        row=tuple(map(int,ky.split(",")));ch,n,d,fs=make(row,X,D)
        Fby={tag(s):fmpq_mpoly(s,R) for _,s in lookup[ky]["factors"] if s not in EXCLUDED}
        out[ky]={}
        for key,proof in by_factor.items():
            if not proof or not all(c["guard"] for c in proof):continue
            rec=exceptional_fibres(key,Fby,fs,row,(ch,n,d,fs,X,D))
            out[ky][key]=rec
            print(ky,key,"exceptional r",len(rec["candidate_r"]),"affine pairs",rec["affine_pairs"],"two-square survivors",len(rec["screened"]),"hits",len(rec["hits"]),flush=True)
            dest.write_text(json.dumps(out,indent=1))

if __name__=="__main__":main()
