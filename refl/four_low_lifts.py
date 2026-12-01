"""Enumerate Mordell-Weil boxes on the three genus-one factors and test original lifts."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import prod
from pathlib import Path
from flint import fmpq
from four_low_elliptic import C,P,pari
from four_decode import make,make_chart,fl,fr,root,coordinates,hpoly,ratroots,equations,regular,pieces,fmpq_poly
from four_height import load_rows,tag,R,fmpq_mpoly

Y,X,t=map(P,("x","y","t"))
def field(F):
    a1,a2,a3,a4,a6=F
    return P.Mod(Y,Y**2+a1*X*Y+a3*Y-X**3-a2*X**2-a4*X-a6)
def val(poly,coords):
    return sum(pari(a)*prod(z**m for z,m in zip(coords,v)) for v,a in poly.to_dict().items())
def maps(key,form,rec):
    E=P.ellinit([pari(z) for z in rec["model"]]) if rec else P.ellinit([0,-18,0,64,0])
    Y0=field(E[:5]);xx,yy=X,Y0
    if rec:
        co=[]
        for n,d in rec["inverse"]:
            co.append(val(fmpq_mpoly(n,C),(xx,yy,1))/val(fmpq_mpoly(d,C),(xx,yy,1)))
        k,r=co
        for centres in reversed(rec["centres"]):
            v=[sum(u[j]*g for u,g in zip(centres,(r,k,k*r))) for j in range(3)]
            k,r=v[0]/v[2],v[1]/v[2]
    else:
        r=1-xx/8;w=yy/8
        D={j:sum(int(a)*r**i for (n,i),a in form.to_dict().items() if n==j) for j in (1,2)}
        k=(-D[1]+4*r**3*(r-1)**2*w)/(2*D[2])
    assert sum(int(a)*k**i*r**j for (i,j),a in form.to_dict().items())==0
    return E,k,r
def functions(g):
    g=g.lift()
    h=[g.polcoef(i,Y) for i in range(2)]
    den=P.lcm(h[0].denominator(),h[1].denominator())
    return [(v*den).simplify() for v in h]+[den]
def series(E,pt,prec):
    e=P(f"O(t^{prec})");a1,a2,a3,a4,a6=E[:5]
    if len(pt)==1:
        v=t**3+e
        for _ in range(prec.bit_length()):
            q=v-t**3-a1*t*v-a2*t*t*v-a3*v*v-a4*t*v*v-a6*v**3
            dq=1-a1*t-a2*t*t-2*a3*v-2*a4*t*v-3*a6*v*v
            v-=q/dq
        return t/v,-1/v
    x,y=pt;dy=2*y+a1*x+a3
    x=x+t+e if dy else x+e
    y=y+e if dy else y+t+e
    for _ in range(prec.bit_length()):
        F=y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6
        if dy:y-=F/(2*y+a1*x+a3)
        else:x-=F/(a1*y-3*x*x-2*a2*x-a4)
    return x,y
def values(E,pt,fs):
    def get(x,y,exp):
        ans=[]
        for a,b,d in fs:
            den=d.subst(X,x)
            if not den:return
            v=(a.subst(X,x)+b.subst(X,x)*y)/den
            if exp:
                if int(v.serprec(t))<1:return
                if v and v.valuation(t)<0:ans.append(None);continue
                v=v.polcoef(0,t)
            ans.append(Fraction(int(v.numerator()),int(v.denominator())))
        return ans
    if len(pt)==2:
        out=get(*pt,False)
        if out is not None:return out
    for prec in (24,64,128,256):
        out=get(*series(E,pt,prec),True)
        if out is not None:return out
    raise ValueError("unresolved rational fibre")
def decode(row,r,k,h_eq):
    ch,n,d,fs,X,D=h_eq;g=None
    for eq in fs:
        f=prod((hpoly(z,r,k) for z in eq),start=fmpq_poly([1]))
        g=f if g is None else g.gcd(f)
    assert g
    trace=[]
    for h in ratroots(g):
        arg=(fl(h),fl(k),fl(r))
        y=coordinates(r,k,h);den=fr(d(*arg)) if d is not None else 1;scale=root(fr(D(*arg)))
        if y is None or not den or not scale:
            trace.append(dict(h=str(h),failure="scale or chart"));continue
        if n is None:
            from four_piezas_plane import ABC,tuples
            gcd=None
            for block in tuples(row)[1]:
                a,b,c=ABC(block,X,D)
                eq=fmpq_poly([c(*arg),b(*arg),a(*arg)])
                gcd=eq if gcd is None else gcd.gcd(eq)
            assert gcd,"unrestricted seventh coordinate"
            spares=[z/scale for z in ratroots(gcd)]
        else:spares=[fr(n(*arg))/den/scale]
        for spare in spares:
            xs=[spare,*[fr(z(*arg))/scale for z in X[1:7]]]
            edges=[1+x*z for x,z in combinations(xs,2)]
            marks=all((regular([xs[i] for i in v]) if typ=="R" else pieces(xs,v))==0 for typ,v in equations(row))
            guard=bool(all(xs) and len(set(xs))==7 and all(edges) and all(typ!="P" or prod(xs[i] for i in sum(v,()))!=1 for typ,v in equations(row)))
            sq=[root(z) for z in edges]
            trace.append(dict(h=str(h),ordinary=guard,marks=marks,squares=sum(z is not None for z in sq),entries=list(map(str,xs))))
    return trace
def main():
    lookup=load_rows();models=json.load(open("four_low_elliptic.json"))
    _,Xs,D=make_chart();cache={};out={}
    for key in ["6f89a274c2c3a59e",*models]:
        owners=[k for k,row in lookup.items() if any(tag(s)==key for _,s in row["factors"])]
        form=next(fmpq_mpoly(s,R) for _,s in lookup[owners[0]]["factors"] if tag(s)==key)
        E,k,r=maps(key,form,models.get(key));fs=list(map(functions,(k,r)))
        Emin,change=E.ellminimalmodel();rank=Emin.ellrank();tors=Emin.elltors()
        generators=Emin.ellsaturation(rank[3],101);assert rank[0]==rank[1]==len(generators)
        bound=16 if len(generators)==2 else 50
        torsion=[[0]] if int(tors[0])==1 else [Emin.ellmul(tors[2][0],i) for i in range(int(tors[0]))]
        multiples=[[Emin.ellmul(G,i) for i in range(-bound,bound+1)] for G in generators]
        stats=Counter();passed=[]
        for idx in product(range(2*bound+1),repeat=len(generators)):
            g=P([0])
            for i,j in enumerate(idx):g=Emin.elladd(g,multiples[i][j])
            for j,T in enumerate(torsion):
                pt=Emin.elladd(g,T);pt=P.ellchangepointinv(pt,change)
                k0,r0=values(E,pt,fs);stats["points"]+=1
                if k0 is None or r0 is None or r0 in (0,-1,1,Fraction(1,2)) or k0 in (0,1):
                    stats["excluded chart value"]+=1;continue
                p=r0*r0-1;q=(2*r0-1)/(r0-1)**2
                if p*k0==q or not root(1+p*k0) or not root(1+q/k0):
                    stats["edge or matching guard"]+=1;continue
                z=dict(multiple=[i-bound for i in idx],torsion=j,r=str(r0),k=str(k0),rows={})
                for ky in owners:
                    row=tuple(map(int,ky.split(",")))
                    if row not in cache:cache[row]=(*make(row,Xs,D),Xs,D)
                    z["rows"][ky]=decode(row,r0,k0,cache[row])
                passed.append(z);stats["passed two squares"]+=1
        hits=[q for item in passed for tr in item["rows"].values() for q in tr if q.get("ordinary") and q["marks"] and q["squares"]==21]
        out[key]=dict(minimal=list(map(int,Emin[:5])),change=list(map(str,change)),rank_bounds=list(map(int,rank[:2])),
                      generators=str(generators),torsion=str(tors),saturation_prime_bound=101,box=bound,stats=stats,survivors=passed,hits=hits)
        print(key,out[key]["minimal"],out[key]["generators"],dict(stats),"hits",len(hits),flush=True)
        Path("four_low_lifts.json").write_text(json.dumps(out,indent=1))

if __name__=="__main__":main()

