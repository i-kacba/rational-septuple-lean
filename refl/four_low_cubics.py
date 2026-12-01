"""Reduce the genus-one plane eliminants by rational plane quadratic transformations."""
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import json
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly
from four_height import load_rows,tag

C=fmpq_mpoly_ctx.get(("a","b","c"))
a,b,c=C.gens()
V=(a,b,c)
def canonical(t):
    m=lcm(*(int(z.denominator) for z in t))
    v=[int(z*m) for z in t];g=gcd(*v)
    if next(j for j in v if j)<0:g=-g
    return tuple(j//g for j in v)

def coeffs(g,i):
    v=[0]*(int(g.degrees()[i])+1)
    for m,t in g.to_dict().items():v[m[i]]+=t
    return fmpq_poly(v)

def roots(g):return [z for z,e in g.roots()]

def points(f):
    pts=set();aff=f.subs({"c":1})
    disc=aff.discriminant("b")
    for x0 in roots(coeffs(disc,0)):
        fibre=aff.subs({"a":x0})
        if not fibre:continue
        for y0 in roots(coeffs(fibre,1)):
            pts.add(canonical((x0,y0,1)))
    for y0 in roots(coeffs(f.subs({"a":1,"c":0}),1)):
        pts.add(canonical((1,y0,0)))
    if not f(0,1,0):pts.add((0,1,0))
    return pts

def mult(f,pt):
    j=next(i for i,v in enumerate(pt) if v)
    aff=f.compose(*(C.constant(1) if i==j else V[i]+fmpq(pt[i],pt[j]) for i in range(3)))
    return min(sum(m) for m in aff.to_dict())

def det(P,Q,R):
    return sum(P[i]*(Q[(i+1)%3]*R[(i+2)%3]-Q[(i+2)%3]*R[(i+1)%3]) for i in range(3))
def transform(f,ps):
    g=f.compose(*(sum(p[j]*v for p,v in zip(ps,V)) for j in range(3)))
    d=g.total_degree()
    t={tuple(int(d-i) for i in m):c for m,c in g.to_dict().items()}
    common=[min(m[i] for m in t) for i in range(3)]
    p=C.from_dict({tuple(i-j for i,j in zip(m,common)):c for m,c in t.items()})
    return p/p.leading_coefficient()
def reduce_model(s):
    h=C.from_dict({(int(i),int(j),0):coef for (i,j),coef in s.to_dict().items()})
    d=h.total_degree();f=C.from_dict({(i,j,d-i-j):t for (i,j,k),t in h.to_dict().items()});seq=[]
    for step in range(30):
        d=f.total_degree()
        if d<=3:break
        pts=points(f)
        pts.update([(1,0,0),(0,1,0),(0,0,1),(1,1,1)])
        mu={p:mult(f,p) for p in pts}
        score,ps=max((sum(mu[p] for p in t),t) for t in combinations(sorted(pts),3) if det(*t))
        print("degree",d,"sum",score,[(mu[p],p) for p in ps],flush=True)
        if score<=d:break
        seq.append(ps);f=transform(f,ps);assert f.total_degree()==2*d-score
    return f,seq
def main():
    from four_height import R,fmpq_mpoly
    keys={"9db593c7866e869c","509edd797d784c06"};saved={}
    for s in sorted({s for row in load_rows().values() for d,s in row["factors"] if tag(s) in keys}):
        f,seq=reduce_model(fmpq_mpoly(s,R));print(tag(s),f,flush=True)
        saved[tag(s)]=dict(F=str(f),centres=seq)
    Path("four_low_cubics.json").write_text(json.dumps(saved,indent=1))

if __name__=="__main__":main()

