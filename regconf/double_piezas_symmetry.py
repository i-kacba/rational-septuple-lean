"""Relabelings, quotient models and normalized finite-field counts for §8."""
from argparse import ArgumentParser
from itertools import chain, combinations, product
from math import comb, prod, sqrt

import sympy as S
from cypari2 import Pari
from cypari2.handle_error import PariError

from double_piezas_sieve import CURVES, load, search_region
from superpositions import ALL_PERMS, GROUPS, transform
from superpositions_genus import analyze, u, z
from superpositions_quotient_counts import available


def quotient(par, curve, t, w, f, a2):
    poly = S.sympify(str(f), locals={str(t): u, str(w): z})
    region = search_region(par, curve, t, w, f, a2)
    if region == 'nonnegative':
        inv = sum(c * u ** (i // 2) * z ** j for (i, j), c in S.Poly(poly, u, z).terms())
        assert S.expand(inv.subs(u, u * u) - poly) == 0
        return inv, 5 if curve.bidegree == (16, 8) else 7
    if region == 'unit':
        sym, rem, generators = S.symmetrize(poly, (u, z), formal=True)
        assert not rem
        inv = sym.subs(dict(zip((x for x, _ in generators), (u, z))), simultaneous=True)
        assert S.expand(inv.subs({u: u + z, z: u * z}, simultaneous=True) - poly) == 0
        return inv, 3
    return None


def stabilizer(marks):
    return [p for p in ALL_PERMS if {transform(m, p) for m in marks} == set(marks)]


def evaluate(poly, x, y, a, b):
    if not poly:
        return 0
    result = 0
    for j in range(int(poly.poldegree(y)), -1, -1):
        row, value = poly.polcoef(j, y), 0
        if row:
            for i in range(int(row.poldegree(x)), -1, -1):
                value = value * a + row.polcoef(i, x)
        result = result * b + value
    return result


def verify_relabelings(par):
    main = next(c for c in CURVES if c.chart == 'H27' and c.bidegree == (5, 5))
    t, w, _, f, scale, decode, *_ = load(par, main)
    A = par.Mod(scale.numerator(), f) / par.Mod(scale.denominator(), f)
    X = decode(t, par.Mod(w, f), A)
    relabelings = [(567, (4, 6, 3, 5, 1, 2, 0)), (598, (4, 5, 2, 6, 0, 3, 1))]
    for orbit, perm in relabelings:
        other = next(c for c in CURVES if c.chart == 'shared' and c.orbit == orbit and c.bidegree[1] == 5)
        x, y, _, g, scale, recover, *_ = load(par, other)
        z = [X[perm.index(i)] for i in range(7)]
        b = A * z[4] ** 2
        p, q = A * z[3] * z[4], A * z[5] * z[6]
        r, U = (1 + 2 * q + p * q) / (p * q - 1), A * z[4] * z[5]
        assert not evaluate(g, x, y, r, U)
        den = evaluate(scale.denominator(), x, y, r, U)
        assert den and evaluate(scale.numerator(), x, y, r, U) == b * den
        assert tuple(recover(r, U, b)) == tuple(entry / z[4] for entry in z)
        print('RELABELING', main.name, other.name, perm, flush=True)


def p_marks(A, scaled):
    def r5(v):
        p = A * A
        a = sum(v) - p * prod(v)
        b = sum(i * j for i, j in combinations(v, 2))
        c = sum(prod(subset) for subset in combinations(v, 4))
        return A * a * a - 4 * (1 + A * b + p * c)

    good = {idx for idx in combinations(range(7), 5) if not r5([scaled[i] for i in idx])}
    for mark in GROUPS['P']:
        _, spare, ends, ((a, b), (c, d)) = mark
        board = set(range(7)) - {spare, *ends}
        if any(tuple(sorted(board | {e})) not in good for e in ends):
            continue
        p, q = A * scaled[a] * scaled[b], A * scaled[c] * scaled[d]
        if p * q != 1 and (p * q - 1) ** 2 == 4 * (1 + p) * (1 + q):
            yield mark


def compatible_marks(par, curve, t, w, f, a2, decode, pair):
    """A failing ordinary modular sample rules out a characteristic-zero identity."""
    rest = set(GROUPS['P'])
    actions = set(stabilizer(pair))
    samples = 0
    for p in (43, 59, 67, 79, 101, 127):
        unit = par.Mod(1, p)
        poly = f * unit
        num, den = (a * unit for a in (a2.numerator(), a2.denominator()))
        found = False
        for r in range(p):
            h = poly.subst(t, r)
            if h.poldegree(w) <= 0:
                continue
            for v in par.polrootsmod(h, p):
                try:
                    A = num.subst(t, r).subst(w, v) / den.subst(t, r).subst(w, v)
                    if not A:
                        continue
                    X = decode(unit * r, v, A)
                    if not all(X) or any(a == b or 1 + A * a * b == 0 for a, b in combinations(X, 2)):
                        continue
                    # Both coordinates can then be lifted off the singular set.
                    if not (h.deriv(w).subst(w, v) or poly.deriv(t).subst(t, r).subst(w, v)):
                        continue
                except (PariError, ZeroDivisionError):
                    continue
                rest.intersection_update(p_marks(A, X))
                assert set(pair) <= rest
                samples += 1
                for perm in tuple(actions):
                    if curve.chart == 'shared':
                        tt = -r if perm[0] == 1 else r
                        ww = A * (r*r-1) / v if perm[5] == 6 else v
                    else:
                        tt, ww = (v, r) if perm[0] == 1 else (r, v)
                    if poly.subst(t, tt).subst(w, ww):
                        actions.remove(perm)
                found = True
                if samples >= 8 and rest == set(pair):
                    return rest, sorted(actions), samples
            if found:
                break
    return rest, sorted(actions), samples


def coefficients(par, f, x, y, p):
    fp = f * par.Mod(1, p)
    return {(i, j): int(par.lift(c)) % p for i in range(int(f.poldegree(x)) + 1)
            for j in range(int(f.poldegree(y)) + 1) if (c := fp.polcoef(i, x).polcoef(j, y))}


def chart(poly, dims, xinfty, yinfty):
    dx, dy = dims
    return {(dx - i if xinfty else i, dy - j if yinfty else j): c for (i, j), c in poly.items()}


def value(poly, x, y, p):
    return sum(c * pow(x, i, p) * pow(y, j, p) for (i, j), c in poly.items()) % p


def shift(poly, x, y, p):
    acc = {}
    for (i, j), c in poly.items():
        left = [(i, 1)] if not x else [(k, comb(i, k) * pow(x, i - k, p) % p) for k in range(i + 1)]
        right = [(j, 1)] if not y else [(k, comb(j, k) * pow(y, j - k, p) % p) for k in range(j + 1)]
        for (i0, ci), (j0, cj) in product(left, right):
            key = i0, j0
            acc[key] = (acc.get(key, 0) + c * ci * cj) % p
    return {ij: c for ij, c in acc.items() if c}


def shift_extension(poly, x, y):
    acc = {}
    for (i, j), c in poly.items():
        left = [(i, 1)] if not x else [(k, comb(i, k) * x**(i-k)) for k in range(i+1)]
        right = [(j, 1)] if not y else [(k, comb(j, k) * y**(j-k)) for k in range(j+1)]
        for (i0, ci), (j0, cj) in product(left, right):
            key = i0, j0
            acc[key] = acc.get(key, 0) + c * ci * cj
    return {ij: c for ij, c in acc.items() if c}


def finite_extension_count(par, f, x, y, p, n):
    """Count the base normalization over an extension, for Frobenius polynomials."""
    if n == 1:
        return finite_count(par, f, x, y, p, None)[0]
    k = par.ffgen(p**n, 'trace_extension')
    dx, dy = (int(f.poldegree(v)) for v in (x, y))
    terms = {ij: c * k**0 for ij, c in coefficients(par, f, x, y, p).items()}
    charts = {(a, b): chart(terms, (dx, dy), a, b) for a, b in product((False, True), repeat=2)}

    def branches(F, depth=0):
        assert F and not F.get((0, 0))
        if F.get((0, 1)) or F.get((1, 0)):
            return 1
        if depth > 20:
            raise ValueError('extension branch depth exceeds 20')
        m = min(i + j for i, j in F)
        tangent = par.Pol([F.get((m-j, j), 0) for j in range(m, -1, -1)], y)
        fh = {(i + j - m, j): c for (i, j), c in F.items()}
        slopes = par.polrootsmod(tangent, k) if tangent.poldegree(y) > 0 else []
        ans = sum(branches(shift_extension(fh, 0, s), depth + 1) for s in slopes)
        if not F.get((0, m)):
            ans += branches({(i, i + j - m): c for (i, j), c in F.items()}, depth + 1)
        return ans

    powers = [k**i for i in range(n)]
    elements = (sum(d * power for d, power in zip(digits, powers)) for digits in product(range(p), repeat=n))
    fm = f * k**0
    count = 0
    for a in chain(elements, (None,)):
        fibre = fm.polcoef(dx, x) if a is None else fm.subst(x, a)
        if not fibre:
            raise ValueError('whole vertical fibre in extension reduction')
        roots = par.polrootsmod(fibre, k) if fibre.poldegree(y) > 0 else ()
        derivative_y = fibre.deriv(y)
        for b in roots:
            if derivative_y.subst(y, b):
                count += 1
            else:
                count += branches(shift_extension(charts[a is None, False], a or 0, b))
        if fibre.poldegree(y) < dy:
            count += branches(shift_extension(charts[a is None, True], a or 0, 0))
    return count


def frobenius(par, p, sums):
    g = len(sums)
    coeff = [1]
    for i in range(1, g+1):
        numerator = -sum(coeff[i-k] * sums[k-1] for k in range(1, i+1))
        assert numerator % i == 0
        coeff.append(numerator // i)
    return par.Pol(coeff + [coeff[i] * p ** (g-i) for i in range(g-1, -1, -1)])


def genus3_factors(par):
    curve = next(c for c in CURVES if c.chart == 'H27' and c.bidegree == (8, 8))
    x, y, _, f, a2, *_ = load(par, curve)
    polynomial, _ = quotient(par, curve, x, y, f, a2)
    g = par(str(polynomial).replace('**', '^')).subst('u', x).subst('z', y)
    discs = [par.factor(h.poldisc(y)) for h in (f, g)]
    for p in map(int, S.primerange(7, 104)):
        if not all(available(par, d, p) for d in discs):
            continue
        powers = (1, 2, 3) if p <= 43 else (1, 2)
        ns = [finite_extension_count(par, g, x, y, p, n) for n in powers]
        nf = [finite_extension_count(par, f, x, y, p, n) for n in (1, 2)]
        P = frobenius(par, p, [a - b for a, b in zip(ns, nf)])
        dp = [int(h.poldegree()) for h, exp in zip(*par.factor(P)) for _ in range(int(exp))]
        print('PRYM', p, 'quotient counts', ns, 'base counts', nf, P, dp, flush=True)
        if len(powers) == 3:
            D = frobenius(par, p, [p**n + 1 - count for n, count in enumerate(ns, 1)])
            print('GENUS3', p, D, [int(h.poldegree()) for h in par.factor(D)[0]], flush=True)


def derivative(poly, axis, p):
    if axis == 0:
        return {(i - 1, j): i * c % p for (i, j), c in poly.items() if i * c % p}
    return {(i, j - 1): j * c % p for (i, j), c in poly.items() if j * c % p}


def series_value(poly, x, y):
    # Input Gen series already carries the characteristic and precision.
    coefficients = {}
    for (i, j), c in poly.items():
        coefficients.setdefault(j, {})[i] = c
    acc = 0
    for j in range(max(coefficients, default=0), -1, -1):
        row = coefficients.get(j, {})
        cj = 0
        for i in range(max(row, default=0), -1, -1):
            cj = cj * x + row.get(i, 0)
        acc = acc * y + cj
    return acc


def lift_count(par, f, n, d, p):
    def square_lifts(u, v):
        return 2 if pow(u * v % p, (p - 1) // 2, p) == 1 else 0

    if (num := n.get((0, 0))) and (den := d.get((0, 0))):
        return square_lifts(num, den)
    if not f.get((0, 1)):
        assert f.get((1, 0))
        f, n, d = ({(j, i): c for (i, j), c in pol.items()} for pol in (f, n, d))
    fy = derivative(f, 1, p)
    t = par('trace_local')
    for prec in (16, 32, 64, 128, 256, 512):
        O = par(f'O(trace_local^{prec})')
        x, y = par.Mod(1, p) * (t + O), par.Mod(1, p) * O
        for _ in range(prec.bit_length()):
            y -= series_value(f, x, y) / series_value(fy, x, y)
        num, den = (series_value(P, x, y) for P in (n, d))
        if num and den:
            m, k = int(par.valuation(num, t)), int(par.valuation(den, t))
            if (m - k) % 2:
                return 1
            return square_lifts(int(par.lift(par.polcoef(num, m, t))),
                                int(par.lift(par.polcoef(den, k, t))))
    raise ValueError('scale residue unresolved at precision 512')


def resolve_origin(par, f, scale, p, depth=0):
    """Count rational branches by point blow-ups in the two tangent charts."""
    assert not f.get((0, 0)) and f
    if f.get((0, 1)) or f.get((1, 0)):
        return 1, lift_count(par, f, *scale, p) if scale else 1
    if depth > 20:
        raise ValueError('plane normalization depth exceeds 20')
    m = min(i + j for i, j in f)
    tangent = {(i, j): c for (i, j), c in f.items() if i + j == m}
    ft = {(i + j - m, j): c for (i, j), c in f.items()}
    st = [{(i + j, j): c for (i, j), c in pol.items()} for pol in scale]
    counts = []
    for slope in range(p):
        if not value(tangent, 1, slope, p):
            counts.append(resolve_origin(par, shift(ft, 0, slope, p),
                          [shift(pol, 0, slope, p) for pol in st], p, depth + 1))
    if not f.get((0, m)):
        fv = {(i, i + j - m): c for (i, j), c in f.items()}
        sv = [{(i, i + j): c for (i, j), c in pol.items()} for pol in scale]
        counts.append(resolve_origin(par, fv, sv, p, depth + 1))
    return sum(a for a, _ in counts), sum(b for _, b in counts)


def finite_count(par, f, x, y, p, scale):
    fp = f * par.Mod(1, p)
    dims = tuple(int(f.poldegree(v)) for v in (x, y))
    fp_terms = coefficients(par, f, x, y, p)
    if scale:
        numer, denom = scale.numerator(), scale.denominator()
        sdims = tuple(max(int(h.poldegree(v)) for h in (numer, denom)) for v in (x, y))
        st = [coefficients(par, h, x, y, p) for h in (numer, denom)]
    charts = {}
    for a, b in product((False, True), repeat=2):
        local = chart(fp_terms, dims, a, b)
        derivs = [derivative(local, k, p) for k in (0, 1)]
        sc = [chart(pol, sdims, a, b) for pol in st] if scale else []
        charts[a, b] = local, derivs, sc
    base, cover = 0, 0
    for a in [*range(p), None]:
        fibre = fp.polcoef(dims[0], x) if a is None else fp.subst(x, a)
        if not fibre:
            raise ValueError('whole vertical fibre in reduction')
        roots = [int(par.lift(v)) for v in par.polrootsmod(fibre, p)] if fibre.poldegree(y) > 0 else []
        if fibre.poldegree(y) < dims[1]:
            roots.append(None)
        for b in roots:
            local, derivs, sc = charts[a is None, b is None]
            aa, bb = a or 0, b or 0
            assert not value(local, aa, bb, p)
            if any(value(d, aa, bb, p) for d in derivs):
                if not scale:
                    base, cover = base + 1, cover + 1
                    continue
                n, d = [value(pol, aa, bb, p) for pol in sc]
                if n and d:
                    base, cover = base + 1, cover + 2 * (pow(n * d % p, (p - 1) // 2, p) == 1)
                    continue
            a0, b0 = resolve_origin(par, shift(local, aa, bb, p), [shift(pol, aa, bb, p) for pol in sc], p)
            base, cover = base + a0, cover + b0
    return base, cover


def quantify(par, curve, t, w, f, a2, inv, number):
    sc = a2 if curve.full_genus != curve.quotient_genus else None
    pols = [(f, curve.quotient_genus, sc)]
    if inv:
        model, genus = inv
        h = par(str(model).replace('**', '^')).subst('u', t).subst('z', w)
        pols.append((h, genus, None))
    discs = [par.factor(h.poldisc(w)) for h, *_ in pols]
    complete = 0
    for p in map(int, S.primerange(43, 251)):
        if not all(available(par, d, p) for d in discs):
            continue
        try:
            notes = [finite_count(par, h, t, w, p, sc) for h, _, sc in pols]
        except (PariError, ValueError, ZeroDivisionError) as e:
            print('SKIP', curve.name, p, str(e), flush=True)
            continue
        counts = tuple(pair[0] for pair in notes) + (notes[0][1],)
        genera = tuple(g for _, g, _ in pols) + (curve.full_genus,)
        traces = tuple(p + 1 - n for n in counts)
        if not all(abs(s) <= 2 * g * sqrt(p) for s, g in zip(traces, genera)):
            raise ValueError((curve.name, p, counts, genera, 'Hasse bound'))
        print('TRACE', curve.name, p, counts, traces, 'genera', genera, flush=True)
        complete += 1
        if complete == number:
            return
    raise ValueError((curve.name, 'insufficient count controls'))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--genus', action='store_true')
    parser.add_argument('--marks', action='store_true')
    parser.add_argument('--relabelings', action='store_true')
    parser.add_argument('--lpoly', action='store_true')
    parser.add_argument('--counts', type=int, default=0)
    parser.add_argument('--model', action='append', default=[])
    args = parser.parse_args()
    par = Pari()
    par.allocatemem(64 * 1024**2, 512 * 1024**2, silent=True)
    par.default('nbthreads', 1)
    if args.lpoly:
        genus3_factors(par)
        return
    if args.relabelings:
        verify_relabelings(par)
        if not (args.genus or args.marks or args.counts):
            return
    for curve in CURVES:
        if args.model and not any(key in curve.name for key in args.model):
            continue
        t, w, _, f, a2, decode, _, pair, extra = load(par, curve)
        inv = quotient(par, curve, t, w, f, a2)
        print('MODEL', curve.name, 'explicit stabilizer', stabilizer((*pair, extra)), flush=True)
        if args.marks:
            marks, actions, n = compatible_marks(par, curve, t, w, f, a2, decode, pair)
            print('PIEZAS', curve.name, n, 'samples', sorted(marks),
                  'stabilizer of supports', stabilizer(marks), 'component candidates', actions, flush=True)
        if inv and args.genus:
            print('QUOTIENT', curve.name, inv[1], flush=True)
            analyze(inv[0])
        if args.counts:
            quantify(par, curve, t, w, f, a2, inv, args.counts)


if __name__ == '__main__':
    main()
