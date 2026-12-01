from fractions import Fraction as F
from math import isqrt
import itertools, random
def issq(q):
    q=F(q)
    if q<0: return False
    n,d=q.numerator,q.denominator
    return isqrt(n)**2==n and isqrt(d)**2==d
# C_a: c with a c+1 = s^2, a(a-c)=t^2  -> s^2+t^2=a^2+1, point (a,1)
def Ca(a, m):
    # line through (a,1): s=a+k, t=1+m k ; s^2+t^2=a^2+1 -> 2ak+k^2+2mk+m^2k^2=0 -> k=-(2a+2m)/(1+m^2)
    k=-(2*a+2*m)/(1+m*m); s=a+k
    return (s*s-1)/a
random.seed(1)
cnt=0
for trial in range(20000):
    a=F(random.randint(-30,30),random.randint(1,30))
    if a==0: continue
    c0=a-1/a
    cs=[Ca(a,F(random.randint(-20,20),random.randint(1,20))) for _ in range(40)]
    cs=[c for c in cs if c!=0]
    for c in cs: assert issq(a*c+1) and issq(1-c/a), (a,c)
    for c,d in itertools.combinations(cs,2):
        if c*d+1!=0 and issq(c*d+1) and c+d!=c0:
            e=(c0-c-d)/(c*d+1)
            S=[a,-1/a,c,d,e]
            ok=all(issq(x*y+1) for x,y in itertools.combinations(S,2))
            cnt+=1
            if not ok: print("FAIL",S)
print("tested quintuples",cnt)
