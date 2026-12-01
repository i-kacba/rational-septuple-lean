"""Intersect small four-mark planes with the ordinary Piezas equations; replay generic guards and exceptional fibres."""
import json
import sys
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'refl'), str(ROOT/'refl/.four-python')]
from cypari2 import Pari
from flint import fmpq_mpoly, fmpq_mpoly_ctx
from four_factored_resultant import factored_resultant
from four_height import tag
from four_low_physical import coeffs, factor_proof, guard_basis
from four_piezas_plane import make, make_chart

# Each entry is (zero-based regconf factor, generic guard). None means that
# the alternative resultant has no common component with the original factor.
TARGETS = {
    '0,560,579,601': [(6, 'entries 2,6 equal')],
    '0,564,607,610': [(0, None), (2, None), (3, None)],
    '0,565,566,573': [(6, 'spare denominator')],
    '0,565,566,595': [(6, 'spare denominator')],
    '0,565,566,608': [(6, 'spare denominator')],
    '0,565,568,605': [(2, 'entries 4,5 equal'), (8, 'entries 3,6 equal'), (9, 'entries 3,6 equal')],
    '0,565,572,604': [(8, 'entries 2,4 equal')],
    '0,565,574,610': [(1, None), (2, None), (4, None), (9, None), (10, None), (11, None)],
    '0,565,572,576': [(1, 'spare denominator'), (4, None), (5, None)],
    '0,565,574,586': [(1, None), (4, None), (5, None), (6, None)],
    '0,565,576,600': [(0, 'spare denominator')],
    '0,565,576,608': [(0, 'spare denominator')],
}

def square(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator

def obstruction(r, k):
    if k in (0, 1):
        return 'k guard'
    p, q = r*r-1, (2*r-1)/(r-1)**2
    if p*k == q:
        return 'entries 4,6 equal'
    if not square(1+p*k):
        return 'first edge nonsquare'
    if not square(1+q/k):
        return 'second edge nonsquare'
    if not (1+p*k)*(1+q/k):
        return 'zero edge'
    raise ArithmeticError(f'unresolved fibre at {(r,k)}')

def main():
    pari = Pari()
    pari.default('nbthreads', 1)
    pari.allocatemem(48 << 20, 384 << 20, silent=True)
    k, r = map(pari, ('k', 'r'))
    ring = fmpq_mpoly_ctx.get(('k','r'))
    _, X, scale = make_chart()
    records = {}
    for key, targets in TARGETS.items():
        model = json.loads((ROOT/'regconf/four_mark_batch'/key/'model.json').read_text())
        assert model['chart'] in ('piezas', 'piezas-scale') and model['variables'] == ['k', 'r']
        row = tuple(map(int, key.split(',')))
        choice, n, d, sides = make(row, X, scale)
        components = set()
        for a,b in product(*sides):
            result = factored_resultant(a,b,'h')
            assert result is not None
            components.update(str(f) for f,e in result if e)
        row_records = []
        for index, guard in targets:
            plane = fmpq_mpoly(model['factors'][index], ring)
            F = pari(str(plane))
            others, matches = [], []
            for form in sorted(components):
                G = pari(form)
                (others if pari.polresultant(F,G,k) else matches).append(G)
            assert bool(matches) == bool(guard)
            degrees = []
            if guard:
                generic = factor_proof(plane, sides, guard_basis(X,scale,n,d))
                assert generic and all(guard in s['guard'] for s in generic)
                degrees = [s['sample_gcd_degree'] for s in generic]
                # A contracted irreducible component leaves an entire h-line over a
                # plane point. One coefficient per first-side factor suffices.
                for side in sides[0]:
                    cuts = (pari(str(c)) for c in coeffs(side) if c)
                    others.append(min((c for c in cuts if pari.polresultant(F,c,k)), key=lambda g:len(str(g))))
            r_values, pairs = set(), set()
            for G in others:
                resultant = pari.polresultant(F,G,k)
                assert resultant
                for rr in pari.nfroots(None,resultant):
                    rx = Fraction(str(rr))
                    r_values.add(rx)
                    if rx in (-1,0,Fraction(1,2),1):
                        continue
                    fibre = pari.gcd(F.subst(r,rr),G.subst(r,rr))
                    assert fibre
                    pairs.update((rx,Fraction(str(kk))) for kk in pari.nfroots(None,fibre))
            exceptional = [[str(rx),str(ky),obstruction(rx,ky)] for rx,ky in sorted(pairs)]
            row_records.append(dict(index=index, factor_id=tag(str(plane)), generic_guard=guard,
                                    generic_gcd_degrees=degrees, candidate_r=list(map(str,sorted(r_values))),
                                    exceptional_pairs=exceptional))
            print(key,index,guard,exceptional,flush=True)
        records[key] = row_records
    return records

if __name__ == '__main__':
    results = main()
    path = ROOT/'disproof/four_mark_intersections.json'
    if '--write' in sys.argv:
        path.write_text(json.dumps(results,indent=2)+'\n')
    else:
        assert results == json.loads(path.read_text())
