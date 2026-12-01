# Build a quintuple with a large regular fifth from a quadruple of the corpus sextuple.
from fractions import Fraction as F
import math
def rsq(q):
    n,d=q.numerator,q.denominator
    a,b=math.isqrt(n),math.isqrt(d); assert a*a==n and b*b==d, q
    return F(a,b)
def fifth(a):
    t={(i,j):rsq(a[i]*a[j]+1) for i in range(4) for j in range(i+1,4)}
    P=a[0]*a[1]*a[2]*a[3]
    S=sum(a); e3=a[0]*a[1]*a[2]+a[0]*a[1]*a[3]+a[0]*a[2]*a[3]+a[1]*a[2]*a[3]
    T=t[0,1]*t[0,2]*t[0,3]*t[1,2]*t[1,3]*t[2,3]
    return (S*(P+1)+2*e3+2*T)/(P-1)**2
s=[F(x) for x in '13/140 65/252 1323/65 7456349972016855/17999179824084484'.split()]
e=fifth(s)
q5=s+[e]
e2=fifth(q5[1:])
q5b=q5[1:]+[e2]
for q in (q5,q5b):
    print(' '.join(f'{x.numerator}/{x.denominator}' for x in q))
    print(max(len(str(abs(x.numerator))) for x in q),'digits', file=__import__('sys').stderr)
