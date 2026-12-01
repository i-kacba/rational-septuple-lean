import sys
from fractions import Fraction as F
from math import gcd
from verify_nm import exact_mask
H=int(sys.argv[1]); thr=int(sys.argv[2])
L=sorted({F(p,q) for q in range(1,H+1) for p in range(1,q) if gcd(p,q)==1})
S=set()
for i,u in enumerate(L):
    for v in L[i+1:]:
        m,_=exact_mask(u.numerator,u.denominator,v.numerator,v.denominator)
        if m[0]+m[1]+m[2]+(1 if any(m[3:]) else 0)>=thr: S.add((u.numerator,u.denominator,v.numerator,v.denominator))
got=set(tuple(map(int,l.split()[:4])) for l in open(sys.argv[3]))
print('brute',len(S),'sieve',len(got),'equal',S==got)
