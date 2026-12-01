"""Genus-two quotient of the smallest everywhere-local double-Piezas curve."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import comb

import sympy as S
from cypari2 import Pari

from double_piezas_sieve import CURVES, decode_fibre, load
from superpositions_closure import sqrtq
from superpositions_h27_closures import as_fraction
from superpositions_genus import analyze, u, z


def evaluate(poly, var, x):
    if not poly:
        return 0
    value = 0
    for i in range(int(poly.poldegree(var)), -1, -1):
        value = value * x + poly.polcoef(i, var)
    return value


def quotient(par, curve, data):
    r, U, _, f, A, *_ = data
    assert curve.bidegree == (16, 8)
    E = par.Mod(U, f)
    a = par.Mod(A.numerator(), f) / par.Mod(A.denominator(), f)
    V = a * (r * r - 1) / E
    assert V != E and not evaluate(f, U, V)
    assert evaluate(A.numerator(), U, V) == a * evaluate(A.denominator(), U, V)
    assert (r * r - 1) / V * a == E
    g = par.minpoly(E + V, 'cross_sum')
    expression = S.sympify(str(g), locals={str(r): u, 'cross_sum': z})
    plane = S.Poly(S.Poly(expression, z).primitive()[1].as_expr(), u, z)
    assert plane.degree(z) == 4 and all(i % 2 == 0 for (i, j), _ in plane.terms())
    g2 = sum(c * u ** (i // 2) * z ** j for (i, j), c in plane.terms())
    return plane.as_expr(), g2


def move(P, a, b):
    coefficients = {}
    for (i, j), c in P.items():
        x = [(i, 1)] if not a else [(k, comb(i, k) * a ** (i - k)) for k in range(i + 1)]
        y = [(j, 1)] if not b else [(k, comb(j, k) * b ** (j - k)) for k in range(j + 1)]
        for (i0, d), (j0, e) in product(x, y):
            key = i0, j0
            coefficients[key] = coefficients.get(key, 0) + c * d * e
    return {ij: c for ij, c in coefficients.items() if c}


def coefficients(poly, x, y):
    return {(i, j): c for i in range(int(poly.poldegree(x)) + 1) for j in range(int(poly.poldegree(y)) + 1)
            if (c := poly.polcoef(i, x).polcoef(j, y))}


def split_roots(par, G, var, extension):
    if G.poldegree(var) <= 0:
        return
    G = G / par.gcd(G, G.deriv(var))
    if G.poldegree(var) == 1:
        yield -G.polcoef(0, var) / G.polcoef(1, var), extension
    elif extension is None:
        for g in par.factor(G)[0]:
            if g.poldegree(var) == 1:
                yield -g.polcoef(0, var) / g.polcoef(1, var), None
            else:
                yield par.Mod(var, g), (var, int(g.poldegree(var)))
    else:
        raise ValueError(('relative extension needed', str(G), str(var)))


def conditions(par, F, basis, extension, slope, rows):
    assert F and not F.get((0, 0))
    m = min(i + j for i, j in F)
    if m == 1:
        return
    for i in range(m - 1):
        for j in range(m - 1 - i):
            values = [P.get((i, j), 0) for P in basis]
            if not any(values):
                continue
            if extension is None:
                rows.append([S.Rational(str(a)) for a in values])
            else:
                v, d = extension
                for k in range(d):
                    rows.append([S.Rational(str(par.lift(a).polcoef(k, v))) for a in values])

    tangent = sum(c * slope**j for (i, j), c in F.items() if i + j == m)
    repeated = par.gcd(tangent, tangent.deriv(slope))
    fh = {(i + j - m, j): c for (i, j), c in F.items()}
    ph = [{(i + j - m + 1, j): c for (i, j), c in P.items() if i + j >= m - 1} for P in basis]
    for s, field in split_roots(par, repeated, slope, extension):
        conditions(par, move(fh, 0, s), [move(P, 0, s) for P in ph], field, slope, rows)

    if F.get((0, m)) or F.get((1, m - 1)):
        return
    fv = {(i, i + j - m): c for (i, j), c in F.items()}
    pv = [{(i, i + j - m + 1): c for (i, j), c in P.items() if i + j >= m - 1} for P in basis]
    conditions(par, fv, pv, extension, slope, rows)


def adjoints(par, f, x, y, genus=2):
    degx, degy = (int(f.poldegree(a)) for a in (x, y))
    basis = list(product(range(degx - 1), range(degy - 1)))
    slope = par.varhigher('adjoint_slope')
    ff = coefficients(f, x, y)
    rows = []
    disc = f.poldisc(y)
    exceptional = [g for g, exponent in zip(*par.factor(disc)) if exponent > 1]
    exceptional.extend(par.factor(f.polcoef(degy, y))[0])
    exceptional = list({str(g / g.pollead(x)): g / g.pollead(x) for g in exceptional}.values())
    for at_x in [None, *exceptional]:
        if at_x is None:
            a, ext = par(0), None
            fx = {(degx - i, j): c for (i, j), c in ff.items()}
            px = [(degx - 2 - i, j) for i, j in basis]
        else:
            a, ext = next(split_roots(par, at_x, x, None))
            fx, px = ff, basis
        g = sum(c * a**i * y**j for (i, j), c in fx.items())
        gx = sum(c * i * a**(i - 1) * y**j for (i, j), c in fx.items() if i)
        singular = par.gcd(par.gcd(g, gx), g.deriv(y))
        for b, field in split_roots(par, singular, y, ext):
            print('singular affine ordinate', str(at_x), str(b), flush=True)
            conditions(par, move(fx, a, b), [move({ij: 1}, a, b) for ij in px], field, slope, rows)
        if not (g.polcoef(degy, y) or g.polcoef(degy - 1, y) or gx.polcoef(degy, y)):
            print('singular infinite ordinate', str(at_x), flush=True)
            fy = {(i, degy - j): c for (i, j), c in fx.items()}
            py = [(i, degy - 2 - j) for i, j in px]
            conditions(par, move(fy, a, 0), [move({ij: 1}, a, 0) for ij in py], ext, slope, rows)
    kernel = S.Matrix(rows).nullspace()
    assert len(kernel) == genus, len(kernel)
    return [S.factor(sum(c * u**i * z**j for (i, j), c in zip(basis, v))) for v in kernel]


def hyperelliptic(F, D, E):
    s = S.Symbol('s')
    resultant = S.resultant(F, E - s * D, z)
    factors = [g for g, _ in S.factor_list(resultant)[1] if S.degree(g, s) and S.degree(g, u)]
    assert len(factors) == 1 and S.degree(factors[0], u) == 2, factors
    A, B, C = S.Poly(factors[0], u).all_coeffs()
    constant, ff = S.factor_list(B * B - 4 * A * C)
    assert constant == 16
    scale = 4 * S.prod(g ** (e // 2) for g, e in ff)
    g = S.factor(S.prod(g for g, e in ff if e % 2))
    return s, g, (A, B, C, scale)


def search_hyperelliptic(par, curve, data, s, H, inverse, height):
    x = par('hyperell_x')
    to_pari = lambda v: par(str(v).replace('**', '^')).subst(str(s), x)
    a, b, c, square_factor = map(to_pari, inverse)
    g = to_pari(H)
    disc = g.poldisc()
    good = [p for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 47, 53, 59) if disc % p]
    for p in good:
        L = par.hyperellcharpoly(g * par.Mod(1, p))
        print('FROBENIUS', p, 'charpoly', str(L), 'factor degrees',
              [int(h.poldegree()) for h in par.factor(L)[0]], flush=True)
    if not height:
        return
    raw = par.hyperellratpoints(g, height)
    rational = {(as_fraction(xx), sign * as_fraction(yy)) for xx, yy in raw for sign in (-1, 1)}
    R_values = {Fraction(0), Fraction(4)}  # the two points at infinity on the sextic
    for xx, yy in sorted(rational):
        xx, yy = par(str(xx)), par(str(yy))
        aa, bb, cc, kk = (pol.subst(x, xx) for pol in (a, b, c, square_factor))
        if aa:
            R = (-bb + kk * yy) / (2 * aa)
            assert aa * R * R + bb * R + cc == 0
        else:
            assert bb
            if -bb + kk * yy:
                print('HYP POINT', xx, yy, 'R infinity', flush=True)
                continue
            R = -cc / bb
        print('HYP POINT', xx, yy, 'R', R, flush=True)
        R_values.add(as_fraction(R))
    r, U, _, f, *_ = data
    for R in sorted(R_values):
        root = sqrtq(R)
        if root is None:
            continue
        for v in {root, -root}:
            u0 = par(str(v))
            h = f.subst(r, u0)
            assert h
            for value in par.nfroots(None, h):
                flag = decode_fibre(par, curve, u0, value, data)
                print('HYP LIFT', R, u0, value, flag, flush=True)
    print('HYP DONE', 'height', height, 'finite model points', len(rational),
          'distinct R values incl infinity', len(R_values), flush=True)


def trace_decomposition(par, data, f4, x, H):
    from double_piezas_symmetry import available, finite_count

    r, U, _, f, *_ = data
    g5 = sum(c * r ** (i // 2) * U ** j for (i, j), c in coefficients(f, r, U).items())
    g4 = par(str(f4).replace('**', '^')).subst('u', r).subst('z', U)
    g2 = par(str(H).replace('**', '^')).subst(str(x), U)
    discs = [par.factor(g.poldisc(U)) for g in (f, g5, g4)]
    done = 0
    for ell in map(int, S.primerange(43, 101)):
        if not g2.poldisc() % ell or not all(available(par, d, ell) for d in discs):
            continue
        a, a5, a4 = [ell+1-finite_count(par, g, r, U, ell, None)[0] for g in (f, g5, g4)]
        a2 = -int(par.hyperellcharpoly(g2 * par.Mod(1, ell)).polcoef(3))
        print('V4 TRACE', ell, (a, a5, a4, a2), (a2, a5-a2, a4-a2, a+a2-a4-a5), flush=True)
        done += 1
        if done == 4:
            break


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument('--genus', action='store_true')
    args.add_argument('--height', type=int, default=0)
    args.add_argument('--traces', action='store_true')
    args = args.parse_args()
    par = Pari()
    par.allocatemem(64 * 1024**2, 512 * 1024**2, silent=True)
    par.default('nbthreads', 1)
    c = CURVES[0]
    data = load(par, c)
    f4, f2 = quotient(par, c, data)
    if args.genus:
        analyze(f4)
        analyze(f2)
    rr = par('quotient_param')
    vv = par.varhigher('quotient_sum', rr)
    fp = par(str(f2).replace('**', '^')).subst('u', rr).subst('z', vv)
    D, E = adjoints(par, fp, rr, vv)
    print('canonical forms', D, E, flush=True)
    x, H, inverse = hyperelliptic(f2, D, E)
    assert S.Poly(H, x).sqf_part().degree() == 6
    print('hyperelliptic', H, 'inverse R from', inverse, flush=True)
    search_hyperelliptic(par, c, data, x, H, inverse, args.height)
    if args.traces:
        trace_decomposition(par, data, f4, x, H)


if __name__ == '__main__':
    main()
