"""Recover Weierstrass and inverse maps from the two plane Riemann-Roch calculations."""
from itertools import combinations
from math import gcd,lcm,prod
import json,re
from pathlib import Path
from flint import fmpq,fmpq_mpoly,fmpz_mat
from cypari2 import Pari
from four_low_cubics import C,V,a,b,c,canonical
from four_height import load_rows,tag,R,fmpq_mpoly
P=Pari()
def singular_poly(s):
    out={}
    for m in re.finditer(r"([+-]?)([0-9]*)((?:[abc][0-9]*)+)",s):
        sign,co,ex=m.groups()
        data={j:int(k or "1") for j,k in re.findall(r"([abc])([0-9]*)",ex)}
        key=tuple(data.get(z,0) for z in "abc")
        out[key]=int(co or "1")*(-1 if sign=="-" else 1)
    return C.from_dict(out)
def basis(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]
def images(coords,bb,f):
    return [prod(z**m for z,m in zip(coords,t))%f for t in bb]
def relations(vals):
    rows=[v.to_dict() for v in vals]
    keys=sorted(set().union(*(z.keys() for z in rows)))
    M=[]
    for k in keys:
        line=[z.get(k,0) for z in rows];D=lcm(*(int(x.denominator) for x in line))
        co=[int(x*D) for x in line];g=gcd(*co);M.append([x//g for x in co])
    ker,n=fmpz_mat(M).nullspace()
    return [canonical([int(ker[i,j]) for i in range(len(rows))]) for j in range(n)]
def equation(coords,f):
    mon=basis(3);vs=images(coords,mon,f)
    w=relations(vs);assert len(w)==1
    return C.from_dict(dict(zip(mon,w[0])))
def inverse(coords,f,g):
    for d in range(1,8):
        mon=[t for t in basis(d) if not all(i>=j for i,j in zip(t,g.monoms()[0]))]
        vs=images(coords,mon,f);n=len(vs)
        result=[]
        for i in range(2):
            cols=[v*c%f for v in vs]+[-v*V[i]%f for v in vs]
            w=relations(cols)
            if not w:break
            num=C.from_dict(dict(zip(mon,w[0][:n])));den=C.from_dict(dict(zip(mon,w[0][n:])))
            assert num and den
            result.append((num,den))
        if len(result)==2:return result
    raise ValueError("inverse map degree")
def pari(z):return P(str(z))
def make(key,rec):
    f=fmpq_mpoly(rec["F"],C)
    raw=[singular_poly(line.partition("=")[2]) for line in Path("four_low_"+key+".rr").read_text().splitlines() if "=" in line]
    den=raw[-1]
    gp=None
    for A,B in combinations(raw[:-1],2):
        if not relations([A,B,den]):
            gp=equation([A,B,den],f);break
    assert gp is not None
    h=gp.subs({"c":0});fac=h.factor()[1];assert len(fac)==1 and fac[0][1]==3
    lin=fac[0][0];u=lin.to_dict()
    X=u.get((1,0,0),0)*A+u.get((0,1,0),0)*B
    Y=A if (0,1,0) in u else B
    F=equation([X,Y,den],f);co=F.to_dict()
    def cc(i,j):return co.get((i,j,3-i-j),0)
    v=cc(0,2);scale=-cc(3,0)/v
    cs=[cc(1,1)/v,-cc(2,0)/v,scale*cc(0,1)/v,-scale*cc(1,0)/v,-scale**2*cc(0,0)/v]
    cs=list(map(pari,cs));E=P.ellinit(cs)
    U=scale*X;W=scale*Y
    # a,b,c now serve as projective Weierstrass coordinates.
    aa=list(map(lambda z:fmpq(str(z)),cs))
    m=a**3+aa[1]*a*a*c+aa[3]*a*c*c+aa[4]*c**3-b*b*c-aa[0]*a*b*c-aa[2]*b*c*c
    assert not m.compose(U,W,den)%f
    inv=inverse([U,W,den],f,m)
    E0,change=E.ellminimalmodel()
    rank=E0.ellrank();tors=E0.elltors()
    print(key,"E",E0[:5],rank,tors,flush=True)
    return dict(model=list(map(str,cs)),minimal=list(map(int,E0[:5])),change=list(map(str,change)),rank=str(rank),torsion=str(tors),
                forward=list(map(str,[U,W,den])),inverse=[list(map(str,z)) for z in inv],centres=rec["centres"])
def main():
    out={k:make(k,r) for k,r in json.load(open("four_low_cubics.json")).items()}
    Path("four_low_elliptic.json").write_text(json.dumps(out,indent=1))

if __name__=="__main__":main()

