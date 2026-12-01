import sys
from fractions import Fraction as F
from math import gcd, isqrt
H=int(sys.argv[1])
L=sorted({F(p,q) for q in range(1,H+1) for p in range(1,q) if gcd(p,q)==1})
def sq(n): return n>=0 and isqrt(n)**2==n
E=set()
for i,u in enumerate(L):
    p,q=u.numerator,u.denominator
    A=p*p+q*q
    for v in L[i+1:]:
        r,s=v.numerator,v.denominator
        B=r*r+s*s
        if sq(2*A*B*(p*p*r*r+q*q*s*s)) and sq(2*A*B*(p*p*s*s+q*q*r*r)): E.add((p,q,r,s))
print(len(E))
got=set(tuple(map(int,l.split())) for l in open(sys.argv[2]))
print('match',got==E, len(got))
