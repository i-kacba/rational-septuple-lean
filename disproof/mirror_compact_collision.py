"""The guarded projection of 565,610,613 lies on the (64,100) component."""
import json
from functools import reduce
from pathlib import Path

import flint
from mirror_compact_interpolate import raw_resultant
from mirror_planes import Pari, ROOT


def run():
    key = '565_610_613'
    data = json.loads((ROOT / 'regconf' / f'mirror_{key}.json').read_text())
    ctx = flint.fmpz_mpoly_ctx.get(('L', 'u'))
    cache = Path(__file__).with_name('.mirror-cache') / f'raw_{key}.txt'
    par = Pari()
    par.allocatemem(128 << 20, 768 << 20, silent=True)
    if cache.exists():
        projected = flint.fmpz_mpoly(cache.read_text(), ctx)
    else:
        projected = raw_resultant(par, data, ctx)
    factors = json.loads(Path(__file__).with_name('mirror_compact_planes.json').read_text())
    large = flint.fmpz_mpoly(factors[key]['64x100_0'], ctx)
    residual, remainder = divmod(projected, large)
    assert not remainder and residual.degrees() == (136, 188)

    # A vertical image component would divide all coefficients in u.
    coeff = {}
    for (i, j), c in residual.terms():
        coeff.setdefault(j, {})[i] = c
    rows = {j: flint.fmpz_poly([v.get(i, 0) for i in range(max(v) + 1)]) for j, v in coeff.items()}
    assert reduce(flint.fmpz_poly.gcd, rows.values()) == 1
    fibre = flint.fmpz_poly([rows[j](2) if j in rows else 0 for j in range(189)])
    assert fibre.degree() == 188

    # Each outer determinant specializes without degree loss at L=2.
    ctx4 = flint.fmpz_mpoly_ctx.get(('L', 'u', 'v', 'w'))
    L, u, v, w = ctx4.gens()
    g, f, h = [flint.fmpz_mpoly(z, ctx4) for z in data['remaining']]
    j, remainder = divmod(L**2 * f - v**2 * h, v*w - L)
    assert not remainder
    middle = [a.resultant(b, 3) for a, b in ((g, f), (f, h), (g, j))]
    at_two = [z.subs({'L': 2}) for z in middle]
    assert all(z.degrees()[2] == t.degrees()[2] for z, t in zip(middle, at_two))
    common = fibre
    degrees = []
    for z in at_two[1:]:
        out = at_two[0].resultant(z, 2)
        univariate = flint.fmpz_poly([out[0, i, 0, 0] for i in range(out.degrees()[1] + 1)])
        common = common.gcd(univariate)
        degrees.append(common.degree())
    print('primitive residual bidegree (136,188), full L=2 fibre, gcd degrees', degrees)
    assert degrees == [28, 0]

    small = flint.fmpz_mpoly(factors[key]['20x28_0'], ctx)
    resultant = small.resultant(large, 0)
    polynomial = flint.fmpz_poly([resultant[0, i] for i in range(resultant.degrees()[1] + 1)])
    assert polynomial.degree() == 2364
    blocks = polynomial.factor_squarefree()[1]
    roots = []
    for block, exponent in blocks:
        irreducibles = block.factor()[1]
        print('intersection multiplicity', exponent, 'factor degrees', sorted(q.degree() for q, _ in irreducibles), flush=True)
        roots.extend((-q[0], q[1], exponent) for q, _ in irreducibles if q.degree() == 1)
    assert sorted(roots) == [(0, 1, 395), (1, 1, 1208), (4, 1, 2)]


if __name__ == '__main__':
    run()
