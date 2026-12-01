from fractions import Fraction as F
from itertools import combinations
from math import isqrt, gcd
from cypari2 import Pari
p=Pari()

def setup(k):
    a=(k-2/k)/2; rt=(k+2/k)/2
    if not a: return
    b=(a-1/a+rt)/2;c=(a-1/a-rt)/2; h=a*b*c
    if not h or len({a,b,c,-1/a})<4:return
    roots=(-b*c,-a*c,-a*b)
    ff=(1+a*b)*(1+a*c)*(1+b*c)
    dx=sum((1-x)*(1-y) for x,y in combinations(roots,2))
    def phi(u):return u+2*dx/(u-1)+4*ff/(u-1)**2
    K=a*h
    roots2=tuple(phi(x) for x in roots); d=tuple(phi(K)-r for r in roots2)
    # X=1/z^2, Y^2=prod(d_i X - K). Scale by prod(d_i) to monic form.
    prod=d[0]*d[1]*d[2]; rr=tuple(K*prod/di for di in d)
    def ec(rr):return p.ellinit([0,-sum(rr),0,sum(x*y for x,y in combinations(rr,2)),-rr[0]*rr[1]*rr[2]])
    return (a,b,c),K,roots2,d,prod,ec(roots2),ec(rr)

def rational_square(x):return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

if __name__=='__main__':
    seen=set(); import sys
    for n in range(2,int(sys.argv[1])+1 if len(sys.argv)>1 else 12):
        for m in range(1,n+1):
            k=F(n,m)
            if gcd(m,n)>1:continue
            z=setup(k)
            if z is None:continue
            abc,K,roots2,d,prod,E2,E3=z
            if abs(abc[0]) in seen:continue
            seen.add(abs(abc[0])); H=p.ellminimalmodel(E3)
            r=p.ellrank(H,0);r2=p.ellrank(p.ellminimalmodel(E2),0)
            print(k,abc[0],list(r2[:2]),list(r[:2]),p.elltors(H)[1],flush=True)
