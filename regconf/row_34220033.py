"""A plane model for rank-zero square-forcing regular-quadruple incidence 34220033."""
import argparse
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, lcm

from cypari2 import Pari
import sympy as s

M, d, E, q = s.symbols('M d E q')
fg = d*d+E-M
f2g2 = 4*d*d*E-2*fg
bc = f2g2-M
b2c2 = 4*fg**2-2*bc
mark = b2c2+d*d-2*bc*d-M
bc_prod = bc**2-b2c2+1
de_prod = (d*d-1)*(E-1)
ext = (M-1)*(b2c2-d*d-E)**2-4*(M-1+bc_prod)*(M-1+de_prod)
denom = 8*d**3+8*d**2-2*d-1
a_sq = (-d+2*q+1)*(-4*d**3+3*d+2*q+1)/denom
assert s.cancel(mark.subs(E,M+q).subs(M,1+a_sq)) == 0
P = s.Poly(s.cancel((ext.subs(E,M+q).subs(M,1+a_sq))*denom**2/q), q, d).as_expr()


def sqrt_frac(value):
    if value < 0:
        return None
    n, m = isqrt(value.numerator), isqrt(value.denominator)
    if n*n == value.numerator and m*m == value.denominator:
        return F(n, m)
    return None


def coeff_evaluator(expr):
    coeffs = tuple(int(c) for c in s.Poly(expr, d).all_coeffs())
    def evaluate(num, den):
        return F(sum(c*num**(len(coeffs)-i-1)*den**i for i,c in enumerate(coeffs)), den**(len(coeffs)-1))
    return evaluate


def search(bound):
    paris = Pari()
    coeffs = [coeff_evaluator(c) for c in s.Poly(P, q).all_coeffs()]
    stats = Counter()
    for den in range(1, bound+1):
        for num in range(-bound, bound+1):
            if not num or abs(num) == den or gcd(num, den) != 1:
                continue
            stats['d_fibres'] += 1
            d0 = F(num, den)
            coeff = [fun(num, den) for fun in coeffs]
            scaling = lcm(*(c.denominator for c in coeff))
            roots = paris.nfroots(None, paris.Pol([int(c*scaling) for c in coeff]))
            for root in roots:
                q0 = F(str(root))
                stats['rational_q'] += 1
                if not q0:
                    continue
                a2 = (-d0+2*q0+1)*(-4*d0**3+3*d0+2*q0+1)/(8*d0**3+8*d0**2-2*d0-1)
                a = sqrt_frac(a2)
                m = 1+a2
                e2 = m+q0
                e = sqrt_frac(e2)
                if not a or not e:
                    continue
                stats['rational_a_e'] += 1
                t = d0*d0+q0
                delta_f = sqrt_frac(d0*d0*e2-t)
                delta_b = sqrt_frac(t*t-(4*d0*d0*e2-2*t-m))
                if not delta_f or not delta_b:
                    continue
                f, g = d0*e+delta_f, d0*e-delta_f
                b, c = t+delta_b, t-delta_b
                xs = (a, *((u*u-1)/a for u in (b,c,d0,e,f,g)))
                stats['fully_decoded'] += 1
                if len(set(xs)) == 7 and 0 not in xs:
                    from itertools import combinations
                    valid = all(sqrt_frac(1+x*y) is not None for x,y in combinations(xs,2))
                    print('ordinary root', d0, q0, 'valid', valid, xs, flush=True)
    print(dict(stats), flush=True)


def genus_checks():
    h, z = s.symbols('h z')
    factors = s.factor_list(P)[1]
    assert len(factors) == 1 and factors[0][1] == 1
    assert P.subs({d:0,q:0}) == 0 and s.diff(P,q).subs({d:0,q:0}) != 0
    disc = s.discriminant(P,q)
    degree18 = next(f for f,e in s.factor_list(disc)[1] if s.degree(f,d) == 18 and e == 1)
    assert s.gcd(degree18, s.diff(degree18,d)) == 1
    assert s.degree(s.gcd(s.Poly(P,q).LC(),disc),d) == 1
    assert s.degree(s.cancel(disc/(d**2*(d-1)**6*(d+1)**2*(2*d+1)**4*denom**4*degree18)),d) == 0
    assert not s.polys.polytools.ground_roots(denom)
    for fibre, root in [(0,-s.Rational(1,2)),(-1,-1)]:
        factorization = s.factor_list(P.subs(d,fibre))[1]
        assert any(e == 2 and s.degree(f,q) == 1 and f.subs(q,root) == 0
                   for f,e in factorization)
        assert s.diff(P,d).subs({d:fibre,q:root}) == 0
    at_one = s.Poly(s.expand(P.subs({d:1+h,q:h*z})),h)
    assert all(at_one.nth(i) == 0 for i in range(3))
    assert s.degree(at_one.nth(3),z) == 3 and s.discriminant(at_one.nth(3),z) != 0
    assert P.subs(d,-s.Rational(1,2)) == -4*q**3
    assert s.diff(P,d).subs({d:-s.Rational(1,2),q:0}) == 0
    assert s.diff(P,d,2).subs({d:-s.Rational(1,2),q:0}) == 54
    q1, q2 = (d-1)/2, -2*d*d-d-s.Rational(1,4)
    assert s.rem(s.expand(P-16*(q-q1)**2*(q-q2)**2),denom,d) == 0
    assert all(s.rem(s.diff(P,d).subs(q,root),denom,d) == 0 for root in (q1,q2))
    assert s.gcd(s.together(q1-q2).as_numer_denom()[0],denom) == 1
    at_infty = s.cancel(h**10*P.subs(q,d*z-d*d).subs(d,1/h))
    assert s.factor(at_infty.subs(h,0)) == -64*(2*z-1)**2*(2*z+1)**2
    for root in (-s.Rational(1,2),s.Rational(1,2)):
        blown_up = s.Poly(s.expand(at_infty.subs(z,root+h*z)),h)
        assert blown_up.nth(0) == blown_up.nth(1) == 0
        assert s.degree(blown_up.nth(2),z) == 2 and s.discriminant(blown_up.nth(2),z) != 0
    print('Genus 7: 18 simple ramification contributions and one contribution 2 at d=-1/2')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int)
    args = parser.parse_args()
    if args.height:
        search(args.height)
    else:
        genus_checks()
