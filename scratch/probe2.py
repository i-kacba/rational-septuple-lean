from fractions import Fraction as F
from math import isqrt
def issq(q):
    if q<0: return False
    n,d=q.numerator,q.denominator
    return isqrt(n)**2==n and isqrt(d)**2==d
def c_of(a,m):
    s=(a*m*m-2*m-a)/(1+m*m)
    return (s*s-1)/a
for a in [F(7,3),F(5,2)]:
    ms=list({F(p,q) for p in range(-15,16) for q in range(1,16)})
    for m in [F(2,5),F(3,7)]:
        c=c_of(a,m)
        hits=[mp for mp in ms if mp!=m and c_of(a,mp)!=0 and issq(c*c_of(a,mp)+1)]
        print(a,m,c,sorted(set(hits)))
