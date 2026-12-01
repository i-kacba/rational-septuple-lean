# find first-stage edges via kappa = ab = m^2-1, m^2+n^2=2, to validate the sieve
from fractions import Fraction as F
from math import gcd, isqrt
def issq(x): x=F(x); return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def rt(x): x=F(x); return F(isqrt(x.numerator),isqrt(x.denominator))
ms=set()
for P in range(-40,41):
    for Q in range(1,41):
        if gcd(P,Q)!=1: continue
        t=F(P,Q); m=(t*t-2*t-1)/(1+t*t); ms.add(abs(m))
kap=sorted({m*m-1 for m in ms if m*m-1!=0})
edges=set()
for q in range(1,400):
    for p in range(1,q):
        if gcd(p,q)!=1: continue
        u=F(p,q); a=(1-u*u)/(1+u*u)
        for k in kap:
            b=k/a
            if abs(b)>=1 or b==0: continue
            if issq(1-b*b):
                be=rt(1-b*b); v=be/(1+abs(b))
                # normalise: v in (0,1) represents |b|
                v=abs(v); 
                if v>1: v=1/v
                uu=u
                pair=tuple(sorted([uu,v]))
                if pair[0]!=pair[1]: edges.add(pair)
print(len(edges))
for e in sorted(edges, key=lambda e: max(e[0].denominator,e[1].denominator))[:30]:
    print(e[0].numerator,e[0].denominator,e[1].numerator,e[1].denominator, 'height',max(e[0].denominator,e[1].denominator))
