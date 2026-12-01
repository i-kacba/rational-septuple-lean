"""Resolve rational boundary points of the two remaining plane models and lift their square scales."""
import json
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from math import prod
from pathlib import Path
from cypari2 import Pari
from cypari2.handle_error import PariError
from flint import fmpq,fmpq_mpoly,fmpq_mpoly_ctx,fmpq_poly
from four_piezas_plane import make_chart,make,tuples

P=Pari();P.allocatemem(128000000,600000000,silent=True)
t=P("t")
R=fmpq_mpoly_ctx.get(("k","r"));K,Y=R.gens()
def roots(f):
    return [(-g[0]/g[1]) for g,v in f.factor()[1] if g.degree()==1]

def centres(f,swap=False):
    a,b=map(int,f.degrees());seen=set()
    for r in [None,*map(fmpq,["0","1","-1","1/2","2","-1/2","1/3","-2","3","-3","1/4","3/4","2/3"])]:
        coeff=[fmpq(0)]*(a+1)
        for (i,j),c in f.to_dict().items():
            coeff[int(i)]+=c*((int(j)==b) if r is None else r**int(j))
        g=fmpq_poly(coeff)
        if not g:continue
        for k in [*roots(g),*([None] if g.degree()<a else [])]:
            yield (r,k) if swap else (k,r)

def move(f,k,r):
    a,b=map(int,f.degrees());co={}
    for (i,j),c in f.to_dict().items():co[a-i if k is None else i,b-j if r is None else j]=c
    return R.from_dict(co).compose(K if k is None else K+k,Y if r is None else Y+r)

def branches(f,steps=()):
    dt=f.to_dict();m=int(min(i+j for i,j in dt))
    if m==1:
        yield f,steps
        return
    assert 1<m and len(steps)<50
    coeff=[dt.get((i,m-i),0) for i in range(m+1)]
    g=fmpq_poly(coeff)
    for a in roots(g):
        j=R.from_dict({(i,i+k-m):v for (i,k),v in dt.items()})
        yield from branches(j.compose(K+a,Y),(*steps,("k/r",str(a))))
    if g.degree()<m:
        j=R.from_dict({(k,i+k-m):v for (i,k),v in dt.items()})
        yield from branches(j,(*steps,("r/k","0")))

def pari_value(a):return P(str(a))
class Polynomial:
    def __init__(self,f,truncate=None):
        if isinstance(f,str):f=fmpq_mpoly(f,R)
        co={}
        for (i,j),v in f.to_dict().items():
            if truncate is None or i+j<truncate:co.setdefault(int(i),{})[int(j)]=P(str(v))
        self.coeff=[]
        for i in range(max(co,default=-1)+1):
            row=co.get(i,{})
            self.coeff.append(P.Polrev([row.get(j,0) for j in range(max(row,default=-1)+1)],P("y")))
    def __call__(self,k,r):
        z=P(0)
        for c in reversed(self.coeff):z=z*k+c.subst(P("y"),r)
        return z

def local(f,steps,k0,r0,prec,swap):
    err=P(f"O(t^{prec})")
    if f.to_dict().get((1,0),0):
        evalf=Polynomial(f,prec);df=Polynomial(f.derivative("k"),prec);y=t+err;x=err
        for _ in range(prec.bit_length()):x-=evalf(x,y)/df(x,y)
    else:
        evalf=Polynomial(f,prec);df=Polynomial(f.derivative("r"),prec);x=t+err;y=err
        for _ in range(prec.bit_length()):y-=evalf(x,y)/df(x,y)
    for typ,ss in reversed(steps):
        if typ=="k/r":x=(P(ss)+x)*y
        else:x,y=y,x*y
    k=1/x if k0 is None else pari_value(k0)+x;r=1/y if r0 is None else pari_value(r0)+y
    return (r,k) if swap else (k,r)

def lift(k,r,h,choice,ext,coordinates=False):
    p=r*r-1;q=(2*r-1)/(r-1)**2;M=p*q;T=(k+q)*(1+p*k)
    v=(T*M-h*h)/(h*h-T);A=v/k
    if not A:return
    S=2*((1+M+2*q)*(A+p)+(1+M+2*p)*(v+q/k))/(1-M)**2
    diff=2*h*(1+v)/(k*(M-1))
    w=[P(0),(S+diff)/2,(S-diff)/2,A,p,k*A,q/k,P(0)]
    how,i,j=choice
    if how=="sibling":
        board=set(ext[i])-{0};L=[w[l] for l in board];m=prod(L)/A**2
        w[0]=2*((1+m)*sum(L)+2*sum(prod(z) for z in combinations(L,3))/A)/(1-m)**2-w[j]
    else:
        b,c=map(set,(ext[i],ext[j]));a,d=sorted((b&c)-{0,7})
        l,=b-c;g,=c-b
        w[0]=(w[l]+w[g]-2*(w[a]+w[d]))/(2+4*w[a]*w[d]/A)
    vals=w[:7]
    if not all(vals) or any(b==c for b,c in combinations(vals,2)):return
    if coordinates:return [z/A.sqrt() for z in vals]
    squares=[A,*(1+b*c/A for b,c in combinations(vals,2))]
    if not all(squares):return
    data=[(int(f.valuation(t)),str(f.polcoef(int(f.valuation(t)),t))) for f in squares]
    odd=[Fraction(c) for n,c in data if n%2];twist=odd[0] if odd else Fraction(1)
    classes=sorted({int(P(q.numerator*q.denominator).core()) for n,c in data for q in [Fraction(c)*(twist if n%2 else 1)]}-{1})
    return dict(orders_units=data,twist=str(twist),square_classes=classes)

def main():
    _,xp,D=make_chart()
    for key in ["0,565,586,606","0,564,601,606"]:
        dest=Path("four_last_places_"+key+".json")
        out=json.loads(dest.read_text()) if dest.exists() else {}
        row=tuple(map(int,key.split(",")))
        choice=make(row,xp,D)[0];_,ext=tuples(row)
        models=json.loads(Path("four_last_"+key+".json").read_text())
        if "Q" in out:continue
        for rec in sorted(models,key=lambda m:(m["id"]=="aeabaa37024e5a41",len(m["F"]))):
            nf=Path("four_last_map_"+rec["id"]+".json")
            if not nf.exists():continue
            funcs=json.loads(nf.read_text());N,Dh=map(Polynomial,[funcs["N"],funcs["D"]])
            f=fmpq_mpoly(rec["F"],R)
            seen=set()
            for swap in (False,True):
                form=f.compose(Y,K) if swap else f
                for a,b in centres(form):
                    k0,r0=(b,a) if swap else (a,b)
                    if (k0,r0) in seen:continue
                    seen.add((k0,r0))
                    ff=move(form,a,b)
                    for reg,steps in branches(ff):
                        res=None
                        for prec in (40,80):
                            try:
                                k,r=local(reg,steps,a,b,prec,swap);h=N(k,r)/Dh(k,r);res=lift(k,r,h,choice,ext)
                                if res:break
                            except (ZeroDivisionError,ArithmeticError,PariError):pass
                        if res is None:continue
                        fld=",".join(map(str,res["square_classes"])) or "Q"
                        if fld not in out:
                            out[fld]=dict(factor=rec["id"],k0=str(k0),r0=str(r0),swap=swap,steps=steps,choice=choice,**res)
                            dest.write_text(json.dumps(out,indent=1));print(key,fld,rec["id"],k0,r0,flush=True)
                        if fld=="Q":break
                    if "Q" in out:break
                if "Q" in out:break
            print("model",rec["id"],len(seen),"centres",list(out),flush=True)
            if "Q" in out:break

if __name__=="__main__":main()
