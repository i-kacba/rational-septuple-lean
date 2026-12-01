"""Classify rational (k,r) where an entire h-fibre could meet a claimed ordinary row."""
from pathlib import Path
import json
from fractions import Fraction
from flint import fmpq
from four_height import load_rows,ratroots,root
from four_low_physical import coeffs
from four_low_exceptions import pol
from four_piezas_plane import make,make_chart

def special(cs):
    pivot=min((z for z in cs if z),key=lambda z:(sum(z.degrees()),len(z.to_dict())))
    rs=set()
    for f,_ in pivot.factor()[1]:
        if not f.degrees()[0]:
            rs.update(ratroots(pol(f,1)));continue
        z=min((z for z in cs if z and z%f),key=lambda z:(sum(z.degrees()),len(z.to_dict())))
        res=f.resultant(z,"k");assert res
        rs.update(ratroots(pol(res,1)))
    out=set()
    for r in rs:
        if r in (-1,0,1,Fraction(1,2)):continue
        v=fmpq(r.numerator,r.denominator);g=None
        for f in cs:
            z=f.subs({"r":v})
            if not z:continue
            u=pol(z,0);g=u if g is None else g.gcd(u)
        assert g is not None
        for k in ratroots(g):out.add((k,r))
    return out
def main():
    _,X,D=make_chart();out={};cache={}
    for ky in load_rows():
        _,_,_,fs=make(tuple(map(int,ky.split(","))),X,D)
        sides=[]
        for group in fs:
            pts=set()
            for f in group:
                key=str(f)
                if key not in cache:cache[key]=special(coeffs(f))
                pts.update(cache[key])
            sides.append(pts)
        pairs=sorted(set.intersection(*sides));ok=[]
        for k,r in pairs:
            if k in (0,1):continue
            p=r*r-1;q=(2*r-1)/(r-1)**2
            if p*k!=q and root(1+p*k) and root(1+q/k):ok.append((k,r))
        out[ky]=dict(common=[[str(k),str(r)] for k,r in pairs],admissible=[[str(k),str(r)] for k,r in ok])
        print(ky,len(pairs),len(ok),flush=True)
        Path("four_constant_projection.json").write_text(json.dumps(out,indent=1))

if __name__=="__main__":main()

