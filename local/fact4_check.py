"""Re-check CONTEXT fact 4 with PARI: model Y^2=(aX+1)(bX+1)(cX+1), O at infinity."""
import cypari2
pari = cypari2.Pari()
from fractions import Fraction as F

def curve(a, b, c):
    # Y^2 = abc X^3 + (ab+ac+bc) X^2 + (a+b+c) X + 1  -> monic: x = abc X, y = abc Y
    k = a*b*c
    a2 = (a*b+a*c+b*c); a4 = (a+b+c)*k; a6 = k*k
    return pari.ellinit([0, str(a2), 0, str(a4), str(a6)]), k

def pt(k, X, Y):
    return [str(k*X), str(k*Y)]

def isdiv2(E, P):
    return bool(pari.ellisdivisible(E, P, 2))

from math import isqrt
def sq(q):
    q = F(q); return F(isqrt(q.numerator), isqrt(q.denominator))

# 1. honest example {1,3,8} with d=120
a, b, c, d = F(1), F(3), F(8), F(120)
E, k = curve(a, b, c)
Y = sq((a*d+1)*(b*d+1)*(c*d+1))
P0 = pt(k, 0, 1); Pd = pt(k, d, Y)
print('{1,3,8}: P_d in 2E?', isdiv2(E, Pd), ' P_0 in 2E?', isdiv2(E, P0),
      ' P_d - P_0 in 2E?', isdiv2(E, pari.elladd(E, Pd, pari.ellneg(E, P0))),
      ' P_d + P_0 in 2E?', isdiv2(E, pari.elladd(E, Pd, P0)))
# 2. degenerate example (paper 1): {1/7,-7, c1,c2,c3}
Q = [F(1,7), F(-7), F(-2457840,628849), F(-12979872,4401943), F(-96360,83167)]
a = Q[0]
for i in range(2, 5):
    for j in range(i+1, 5):
        E, k = curve(a, Q[i], Q[j])
        tors = pari.elltors(E)
        print('triple {a,c%d,c%d}: torsion' % (i, j), tors[1], ' rank bound', end=' ')
        Ta = pt(k, -1/a, 0)
        P0 = pt(k, 0, 1)
        print(' T_a in 2E?', isdiv2(E, Ta), ' T_a - P0 in 2E?', isdiv2(E, pari.elladd(E, Ta, pari.ellneg(E, P0))))
