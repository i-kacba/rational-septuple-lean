# Quartic v^2 = d^2 u^4 + b u^3 + c u^2 + e u + f  <->  Weierstrass Y^2 = X^3 + al X^2 + a4 X + a6
from fractions import Fraction as Fr
import cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
from math import isqrt
def issq(q):
    q=Fr(q)
    if q<0: return False
    n,d=q.numerator,q.denominator
    return isqrt(n)**2==n and isqrt(d)**2==d
def sqrtq(q):
    q=Fr(q); return Fr(isqrt(q.numerator),isqrt(q.denominator))
class Quartic:
    def __init__(s,d,b,c,e,f):
        s.d,s.b,s.c,s.e,s.f=map(Fr,(d,b,c,e,f))
        d,b,c,e,f=s.d,s.b,s.c,s.e,s.f
        C=c-b*b/(4*d*d); s.C=C
        al=4*C+b*b/(d*d); be=2*b*e/d-8*d*f; ga=e*e-4*C*f
        s.coef=[Fr(0),al,Fr(0),8*d*be,64*d*d*ga]
        s.E=pari.ellinit([pari(str(x)) for x in s.coef])
    def to_uv(s,P):
        # P = pari point [X,Y]; returns (u,v) or None (point at infinity / bad)
        if len(P)==1: return None
        X=Fr(str(P[0])); Y=Fr(str(P[1]))
        d,b,c,e,f,C=s.d,s.b,s.c,s.e,s.f,s.C
        Z=X/(8*d); W=Y/(8*d)
        den=2*(2*d*Z+C)
        if den==0: return None
        u=(W-(b/d)*Z-e)/den
        v=Z-d*u*u-(b/(2*d))*u
        return u,v
    def check(s,u,v):
        d,b,c,e,f=s.d,s.b,s.c,s.e,s.f
        return v*v==d*d*u**4+b*u**3+c*u*u+e*u+f
