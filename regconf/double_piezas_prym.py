"""Split Prym of the genus-five H27 (8,8) plane curve."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod

from cypari2 import Pari
import sympy as S

from double_piezas_genus2 import adjoints
from double_piezas_sieve import CURVES, load, projection
from superpositions_genus import fibre, u, z


def coefficient_matrix(expressions):
    denom = S.lcm([S.cancel(g).as_numer_denom()[1] for g in expressions])
    polys = [S.Poly(S.cancel(g * denom), u, z) for g in expressions]
    terms = sorted({monomial for g in polys for monomial in g.monoms()})
    return S.Matrix([[g.coeff_monomial(m) for g in polys] for m in terms])


def prym_model(par, plane, forms):
    num, den = u*z, 1+(1-u)*z

    def transform(g, dx, dy):
        return sum(c*u**(dx-i)*num**j*den**(dy-j) for (i, j), c in S.Poly(g, u, z).terms())

    assert S.expand(transform(plane, 8, 4) - plane) == 0
    images = [-u*transform(q, 6, 2) for q in forms]
    plus, minus = ([S.expand(a+sgn*b) for a, b in zip(forms, images)] for sgn in (1, -1))
    P = [plus[i] for i in coefficient_matrix(plus).rref()[1]]
    M = [minus[i] for i in coefficient_matrix(minus).rref()[1]]
    assert len(P) == 3 and len(M) == 2

    squares = list(combinations_with_replacement(range(3), 2))
    reduce = lambda expr: S.cancel(S.rem(expr, plane, z))
    even = [reduce(P[i]*P[j]) for i, j in squares]
    anti = [reduce(M[i]*M[j]) for i, j in ((0, 0), (0, 1), (1, 1))]
    cross = [reduce(a*b) for a in P for b in M]
    assert coefficient_matrix(even+cross).rank() == 12
    relation = coefficient_matrix(even+anti)
    vectors = relation[:, :6].gauss_jordan_solve(relation[:, 6:])[0]
    mats = []
    for index in range(3):
        Q = S.zeros(3)
        for (i, j), c in zip(squares, vectors[:, index]):
            Q[i, j] = Q[j, i] = c if i == j else c/2
        mats.append(Q)
        print('CANONICAL QUADRIC MATRIX', Q, flush=True)
    k = S.Symbol('k')
    H = S.Poly(S.factor(-(mats[0]+2*k*mats[1]+k*k*mats[2]).det()), k)
    assert H.degree() == 6 and H.sqf_part().degree() == 6
    return H, mats


def split_elliptic(par, h):
    k = h.gens[0]
    # Conjugate the branch involution with fixed points -4/3 and -8/11 to k -> -k.
    top, bottom = -S.Rational(4, 3)+S.Rational(8, 11)*k, 1-k
    res = S.Poly(sum(c*top**i*bottom**(6-i) for (i,), c in h.terms()), k)
    res = S.Poly(res.as_expr()*S.Rational(35937, 8)**2, k)
    assert res.as_expr() == 11664*k**6+156816*k**4+1054152*k*k+1771561
    c0, c1, c2, c3 = (int(res.nth(j)) for j in (0, 2, 4, 6))
    curves = []
    for a, b, c, d in ((c3, c2, c1, c0), (c0, c1, c2, c3)):
        E = par.ellminimalmodel(par.ellinit([0, b, 0, a*c, a*a*d]))
        print('ELLIPTIC', list(E)[:5], 'conductor', par.ellglobalred(E)[0],
              'rank', par.ellrank(E), 'torsion', par.elltors(E)[0], flush=True)
        assert par.ellrank(E)[1] == 0
        curves.append(E)
    return curves


def small_canonical_counts(mats):
    coords = S.symbols('c0:5')
    v = S.Matrix(coords[:3])
    forms = [S.expand((v.T * M * v)[0]) for M in mats]
    a, b = coords[3:]
    ideal = [a*a-forms[0], a*b-forms[1], b*b-forms[2]]
    jac = S.Matrix(ideal).jacobian(coords)
    minors = [S.expand(jac[:, indices].det()) for indices in combinations(range(5), 3)]
    for p in (3, 7, 13, 17, 19, 23, 29, 31):
        as_int = lambda q: int(q.p) * pow(int(q.q), -1, p) % p
        terms = [[(powers, as_int(c)) for powers, c in S.Poly(g, *coords[:3]).terms()] for g in forms]
        roots = [[t for t in range(p) if (t*t-v) % p == 0] for v in range(p)]
        number = 0
        points_at_three = []
        for i in range(3):
            for tail in product(range(p), repeat=2-i):
                point = (0,)*i+(1,)+tail
                C, D, E = (sum(c*prod(x**j for x, j in zip(point, powers)) for powers, c in data) % p
                           for data in terms)
                for x, y in product(roots[C], roots[E]):
                    if (x*y-D) % p == 0:
                        number += 1
                        if p == 3:
                            points_at_three.append((*point, x, y))
        print('CANONICAL COUNT', p, number, flush=True)
        if p == 3:
            print('CANONICAL POINTS', p, points_at_three, flush=True)
        if number > 8:
            continue
        reductions = [S.Poly(g, *coords) for g in [*ideal, *minors]]
        equations = [sum(as_int(c)*prod(x**j for x, j in zip(coords, powers))
                         for powers, c in g.terms()) for g in reductions]
        smooth = True
        for i, x in enumerate(coords[:3]):
            substitution = {**dict.fromkeys(coords[:i], 0), x: 1}
            remaining = coords[i+1:]
            g = S.groebner([equation.subs(substitution) for equation in equations], *remaining, modulus=p)
            smooth &= list(g) == [1]
        print('CANONICAL SMOOTHNESS', p, smooth, flush=True)


def main():
    par = Pari()
    par.allocatemem(64 * 1024**2, 512 * 1024**2, silent=True)
    par.default('nbthreads', 1)
    curve = next(c for c in CURVES if c.chart == 'H27' and c.bidegree == (8, 8))
    data = load(par, curve)
    x, y, f = projection(curve, *data[:2], data[3])
    plane = S.sympify(str(f), locals={str(x): u, str(y): z})
    H, mats = prym_model(par, plane, adjoints(par, f, x, y, 5))
    print('PRYM SEXTIC', H.as_expr(), flush=True)
    E = split_elliptic(par, H)
    g = par(str(H.as_expr()).replace('**', '^'))
    T = par('x')
    orders = []
    for p in (13, 31, 41, 43, 53, 59, 61, 67, 79, 83, 89, 97, 101, 103):
        traces = [int(par.ellap(a, p)) for a in E]
        counts = [p+1-t for t in traces]
        orders.append(prod(counts))
        assert par.hyperellcharpoly(g * par.Mod(1, p)) == prod(T*T-t*T+p for t in traces)
        print('PRYM TRACES', p, traces, counts, flush=True)
    print('PRYM TORSION BOUND', gcd(*orders), flush=True)

    total = 0
    for k in ('infty', 0, 1, 2, S.Rational(1, 2)):
        branches = fibre(plane, 4, k)
        rational = [e for e in branches if e[0] == e[1]]
        total += len(rational)
        print('RATIONAL BOUNDARY', k, rational, flush=True)
    assert total == 8
    small_canonical_counts(mats)


if __name__ == '__main__':
    main()
