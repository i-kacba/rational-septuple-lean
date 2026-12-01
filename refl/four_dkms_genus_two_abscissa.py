"""Search the signed hyperelliptic abscissa on two reciprocal DKMS projections."""
import json
from fractions import Fraction

import sympy as sp
from cypari2 import Pari

from four_expensive_mixed import build, decode
from four_low_queue import ROOT


ROWS = {'315,561,578,581': '7c6478ad2dad991d', '315,561,578,583': 'f0d306b2c3938141'}
HEIGHT = 10**8


def main():
    a, r, U, v = sp.symbols('a r U v')
    first, second = [sp.sympify(build(key)['forms'][ident].replace('^', '**')) for key, ident in ROWS.items()]
    assert sp.cancel(r**8*first.subs({r: 1/r, U: r*r*U}, simultaneous=True)-second) == 0
    g = r**4*(v-1)**2*(v+1) + r**3*(2-2*v) + r**2*(2*v*v-2*v-2) - 4*r-2
    assert sp.expand(first.subs(U, v*v) + g*g.subs(v, -v)) == 0
    A, B, C = 2*(a*a-a-1), a**3+2*a-4, 2*a*a-2
    assert sp.cancel(g.subs(v, 1+a/r) - (A*r*r+B*r+C)) == 0
    f = a*(a**5-12*a**3+8*a*a+36*a-32)
    assert sp.expand(B*B-4*A*C-f) == 0 and sp.gcd(f, f.diff(a)) == 1
    pari = Pari()
    curve = pari(str(f.expand()).replace('a', 'x').replace('**', '^'))
    # PARI's two-entry bound is inclusive on numerator and denominator.
    points = [tuple(Fraction(str(q)) for q in point) for point in pari.hyperellratpoints(curve, [HEIGHT, HEIGHT])]
    assert len(set(points)) == len(points)
    records = {key: {'factor': ident, 'pairs': [], 'trace': []} for key, ident in ROWS.items()}
    for x, y in points:
        assert max(abs(x.numerator), x.denominator) <= HEIGHT and y*y == f.subs(a, x)
        leading = 2*(x*x-x-1)  # Its roots have discriminant 5.
        t = (y-(x**3+2*x-4))/(2*leading)
        if t in (-1, 0, 1):
            continue
        u = (1+x/t)**2
        for key, (r0, u0), eq in zip(ROWS, ((t, u), (1/t, t*t*u)), (first, second)):
            assert eq.subs({r: r0, U: u0}) == 0
            records[key]['pairs'].append(list(map(str, (r0, u0))))
            records[key]['trace'].extend(decode(key, r0, u0))
    result = dict(coordinate='a=r*(v-1) on the first chart, after reciprocal transport on the second',
                  height=HEIGHT, curve=str(f), points=[list(map(str, q)) for q in points], rows=records)
    path = ROOT/'dkms_genus_two_abscissa.json'
    path.write_text(json.dumps(result, indent=2))
    print(len(points), 'affine points')
    for key, rec in records.items():
        print(key, len(rec['pairs']), 'signed fibres,', len(rec['trace']), 'decoded traces')


if __name__ == '__main__':
    main()
