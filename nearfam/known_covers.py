from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from cypari2 import Pari
import sympy as s

from census import is_sq, check
from extras import konavle

P=Pari()
x=s.symbols('x')
olive_base=x**4-2*x**3+12*x**2-96*x+128
olive_gate=x**14+48*x**13-160*x**12+640*x**11-3072*x**10-6144*x**9+151552*x**8-860160*x**7+3457024*x**6-13926400*x**5+47644672*x**4-108527616*x**3+147849216*x**2-109051904*x+33554432
konavle_base=129*x*x+48*x+48
konavle_gate=2704*x**8-8*x**7+37057*x**6+85798*x**5+47617*x**4+17200*x**3-1184*x**2-2816*x+256
cf_base=x**4-17*x*x+25
cf_gate1=4*x**6-8*x**4-140*x*x+225
cf_gate2=9*x**6-140*x**4-200*x*x+2500


def genus(name, pols):
    assert all(s.degree(s.gcd(g,s.diff(g,x)),x)==0 for g in pols)
    assert all(s.degree(s.gcd(g,h),x)==0 for g,h in combinations(pols,2))
    b=sum(s.degree(g,x) for g in pols)+any(s.degree(g,x)%2 for g in pols)
    print(name,'branch places',b,'genus',1+2**(len(pols)-2)*(b-4),flush=True)


def konavle_probe(height):
    f=P.Pol([int(c) for c in s.Poly(konavle_gate,x).all_coeffs()])
    points=P.hyperellratpoints(f,height)
    count=0
    for v in sorted({F(str(pt[0])) for pt in points}):
        q=129*v*v+48*v+48
        eligible=is_sq(v) and is_sq(q)
        print('psi-square',v,'both source roots',eligible,flush=True)
        if not eligible:
            continue
        rt=lambda a:F(isqrt(a.numerator),isqrt(a.denominator))
        try:
            vals=konavle(rt(v),rt(q))
        except ZeroDivisionError:
            continue
        if len(set(vals))==7 and all(vals):
            assert not check(vals),vals
            print('VERIFIED SEPTUPLE',vals,flush=True)
            count+=1
    print('height',height,'affine quotient points',len(points),'septuples',count,flush=True)


if __name__=='__main__':
    genus('olive',[olive_base,olive_gate])
    genus('konavle',[x,konavle_base,konavle_gate])
    genus('complementary',[cf_base,cf_gate1,cf_gate2])
    konavle_probe(200_000)
