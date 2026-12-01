from fractions import Fraction as F
from math import isqrt
import itertools
sq=lambda q: q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
def rt(q): return F(isqrt(q.numerator),isqrt(q.denominator))
a,b,c,d,e,f=F(363,680),F(136,165),F(600,187),F(1054,165),F(-319,2040),F(8325,1496)
S=[a,b,c,d,e,f]
print('sextuple:',all(sq(x*y+1) for x,y in itertools.combinations(S,2)))
print('ad=',a*d,'bc=',b*c, 'Piezas (abcd-3)^2 vs 4(ad+bc+3):', (a*b*c*d-3)**2, 4*(a*d+b*c+3))
def fifths(q):
    a1,a2,a3,a4=q
    P=a1*a2*a3*a4; s1=sum(q); s3=a1*a2*a3+a1*a2*a4+a1*a3*a4+a2*a3*a4
    R=1
    for x,y in itertools.combinations(q,2): R*=x*y+1
    r=rt(R)
    return [((s1)*(P+1)+2*s3+sg*2*r)/(P-1)**2 for sg in (1,-1)]
print('fifths(a,b,c,d)=',fifths([a,b,c,d]),' e,f=',e,f)
print('fifths(a,b,c,e)=',fifths([a,b,c,e]))
print('fifths(b,d,e,f)=',fifths([b,d,e,f]))
