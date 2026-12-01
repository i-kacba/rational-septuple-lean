"""Search one two-quintuple, one-quadruple antipodal incidence via a genus-2 quotient."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt

from cypari2 import Pari


def square(value):
    return (value >= 0 and isqrt(value.numerator)**2 == value.numerator
            and isqrt(value.denominator)**2 == value.denominator)


def chi_gate(d, x):
    return square(d * (1 + x*x))


def decode(a, x, t):
    leaves = (x, 1/x, t, 1/(a*x*t), x/(a*t))
    return (a, -1/a, *((a*a*u*u-1)/(a*(1+u*u)) for u in leaves))


def check(xs):
    return len(set(xs)) == 7 and 0 not in xs and all(
        square(1 + left*right) for left, right in combinations(xs, 2))


def x_fibers(pari, xmax, tmax):
    var = pari('x')
    stats = Counter()
    for q in range(2, xmax+1):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            stats['fibres'] += 1
            x = F(p, q)
            d = 1 + x*x
            quot = (p*p+q*q) * (1+var**2) * (q**4+p**4*var**2) * (p**4+q**4*var**2)
            roots = {abs(F(str(point[0]))) for point in pari.hyperellratpoints(quot, tmax)}
            stats['quotient_abscissae_up_to_sign'] += len(roots)
            for t in sorted(roots):
                if not t:
                    stats['zero_abscissa'] += 1
                    continue
                if all(chi_gate(d, arg) for arg in (t, t*x*x, t/(x*x))):
                    stats['three_roots'] += 1
                    print(f'CANDIDATE x={x}, t={t}', flush=True)
                    yield x, t, d
                else:
                    stats['failed_individual_square'] += 1
    print(dict(stats), flush=True)


def a_fiber(pari, x, t, d, amax):
    var = pari('x')
    quo = pari(1)
    for factor in (F(1), t*t, t*x, t/x):
        quo *= factor.denominator**2 + factor.numerator**2 * var**2
    for a in sorted({abs(F(str(point[0]))) for point in pari.hyperellratpoints(quo, amax)} - {F(0)}):
        if all(chi_gate(d, arg) for arg in (a, a*t*t, a*t*x, a*t/x)):
            xs = decode(a, x, t)
            print('anchor', a, 'entries', [str(value) for value in xs], 'valid', check(xs), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('xmax', type=int)
    parser.add_argument('tmax', type=int)
    parser.add_argument('amax', type=int)
    args = parser.parse_args()
    pari = Pari()
    for parameters in x_fibers(pari, args.xmax, args.tmax):
        a_fiber(pari, *parameters, args.amax)
