# Reflection-symmetric septuple {tau, x_k, iota(x_k)}: sigma=2u/(1+u^2)=sin2phi, kappa=cos2phi, tau=sigma/kappa
# x=(sigma+c)/kappa with c=cos(alpha) rational angle, need 1+sigma*c square;
# pair conditions: 1+sigma(c1+c2)+c1c2 square and 1-c1c2 square.
import sys, itertools
from gmpy2 import mpq, is_square, gcd
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
from fractions import Fraction as F
def verify(S):
    S=[F(int(x.numerator),int(x.denominator)) for x in S]
    from math import isqrt
    def sq(q): return q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
    return len(set(S))==7 and all(x!=0 for x in S) and all(sq(x*y+1) for x,y in itertools.combinations(S,2))
U,M=int(sys.argv[1]),int(sys.argv[2])
us=sorted({mpq(p,q) for q in range(1,U+1) for p in range(1,U+1) if gcd(p,q)==1 and p!=q})
cs=sorted({(1-mpq(p,q)**2)/(1+mpq(p,q)**2) for q in range(1,M+1) for p in range(0,M+1) if gcd(p,q)==1})
cs=[c for c in cs if c not in (1,-1,0)]
cs=sorted(set(cs)|{-c for c in cs})
best=0
for u in us:
    s=2*u/(1+u*u); k=(1-u*u)/(1+u*u)
    if k==0: continue
    good=[c for c in cs if issq(1+s*c)]
    adj={c:set() for c in good}
    for c1,c2 in itertools.combinations(good,2):
        if issq(1-c1*c2) and issq(1+s*(c1+c2)+c1*c2):
            adj[c1].add(c2); adj[c2].add(c1)
    E=sum(len(v) for v in adj.values())//2
    tri=[]
    for c1 in good:
        for c2 in adj[c1]:
            if c2>c1:
                for c3 in adj[c1]&adj[c2]:
                    if c3>c2: tri.append((c1,c2,c3))
    if tri:
        tau=s/k
        for c1,c2,c3 in tri:
            xs=[(s+c)/k for c in (c1,c2,c3)]
            S=[tau]+xs+[(tau-x)/(1+tau*x) for x in xs]
            print("TRIANGLE u=",u,"S=",[str(z) for z in S],"verify",verify(S),flush=True)
    print(f"u={u} good={len(good)} E={E} tri={len(tri)}",flush=True)
