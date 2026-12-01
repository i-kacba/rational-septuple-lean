"""Replay pole-cluster certificates by expanding each monomial over Q."""
from fractions import Fraction
from itertools import product
from functools import lru_cache
from math import comb,isqrt,prod
from pathlib import Path
import json
from four_dyadic_model import terms,systems
from four_dyadic_verify import certify
from four_tropical import separated,invmod
from exceptional_four_real import equations

@lru_cache(maxsize=256)
def expansion(eq,comp,tiny):
    C=dict(comp);primary=min(C.values());coeff={}
    for ex,a in terms(eq):
        terms_t=[];offset=[]
        for i,e in enumerate(ex):
            if i in C:
                terms_t.append(-e)
                offset.append((0,) if i==C[i] else range(e+1))
            else:
                terms_t.append(e*(2 if i in tiny else 1));offset.append((0,))
        for js in product(*offset):
            d=sum(terms_t)+sum(js);v=[0]*7;c=a
            for i,e in enumerate(ex):
                if i not in C:v[i]+=e;continue
                j=js[i];v[i]+=j;c*=comb(e,j)
                if C[i]!=primary:v[C[i]]+=e-j
            mon=(d,tuple(v));coeff[mon]=coeff.get(mon,0)+c
    lo=min(d for (d,v),c in coeff.items() if c)
    return [(d-lo,v,c) for (d,v),c in coeff.items() if c]

def zero(f,v):
    return sum(c*prod(z**m for z,m in zip(v,e)) for d,e,c in f if not d)
def deriv(f,v,j):
    return sum(c*e[j]*prod(z**(m-(i==j)) for i,(z,m) in enumerate(zip(v,e))) for d,e,c in f if not d and e[j])
def is_square(z):
    z=Fraction(z)
    return z>0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator

def main():
    qn=pn=0
    for f in Path("four_tropical_places").glob("*.json"):
        row=tuple(map(int,f.stem.split(",")));z=json.loads(f.read_text())
        for ps,c in z.get("local",{}).items():
            p=int(ps);assert all(a%p for a in c["u"])
            assert certify(row,p,c["w"],c["u"],equations(row))==[c["n"],c["e"]]
            pn+=1
        if "rational" not in z:continue
        c=z["rational"];p,T,n=c["p"],c["T"],c["n"];m=p**n
        comp=tuple(map(tuple,c["comp"]));tiny=tuple(c["tiny"]);C=dict(comp);primary=min(C.values())
        v=list(map(Fraction,c["v"]));A=[1 if j==primary else v[j] for j in set(C.values())]
        assert all(is_square(a) for a in A)
        assert all(is_square(1+a*v[i]) for a in A for i in range(7) if i not in C and i not in tiny)
        cols=[i for i in range(7) if i!=primary]
        orig,tree=systems(row);eq=tree if c["system"]=="vieta" else orig
        F=[expansion(e,comp,tiny) for e in eq]
        assert all(zero(z,v)==0 for z in F)
        J=[[deriv(z,v,j) for j in cols] for z in F]
        assert invmod([[int(z.numerator)*pow(int(z.denominator),-1,p)%p for z in a] for a in J],p,p)
        x=c["jet"]
        assert T%p==0 and all((b*a.denominator-a.numerator)%p==0 for a,b in zip(v,x))
        for z in F:
            assert sum(pow(T,d,m)*a*prod(pow(b,i,m) for b,i in zip(x,e)) for d,e,a in z)%m==0
        assert separated(row,comp,tiny,x,p,n,T)
        qn+=1
    print(qn,"ordinary rational boundary places and",pn,"original-equation odd-prime Hensel witnesses verified")

if __name__=="__main__":main()
