"""Projective x-line sieve and exact decoding for the open §8 curves."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import NamedTemporaryFile

import sympy as S
from cypari2 import Pari
from cypari2.handle_error import PariError

import superpositions_h27_closures as h27
import superpositions_h27_more as more
import superpositions_shared_pair as shared
from superpositions import canonical
from superpositions_closure import sqrtq
from superpositions_weak import pieces, regular, square


HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Curve:
    chart: str
    orbit: int
    bidegree: tuple[int, int]
    projection: str
    quotient_genus: int
    full_genus: int

    @property
    def name(self):
        i, j = self.bidegree
        suffix = str(i) if self.chart == 'long' else f'{i}x{j}'
        return f'closure_{"shared" if self.chart == "shared" else "H27"}_{self.orbit}_{suffix}'


CURVES = sorted([
    *[Curve('shared', key[0], key[1:], 'r', genus, shared.FULL_GENUS[key])
      for key, genus in shared.GENUS.items()],
    *[Curve('H27', key[0], key[1:],
            'lambda' if key[1] == key[2] else 'w' if key[1] <= key[2] else 't', *genera)
      for key, genera in more.GENERA.items()],
    Curve('long', 595, (13, 15), 'lambda', 19, 19),
    Curve('long', 595, (14, 16), 'lambda', 20, 20),
    Curve('long', 600, (16, 20), 'lambda', 26, 26),
], key=lambda c: (c.full_genus, c.quotient_genus, c.name))

# All-height obstructions in REPORT.md §8. Keep the catalogue above available
# for reproducing the algebraic and arithmetic certificates.
EXCLUDED = frozenset({'closure_shared_596_16x8', 'closure_H27_598_8x8'})


def alternate_projection(curve):
    if curve.chart == 'shared':
        return replace(curve, projection='U')
    return replace(curve, projection='w' if curve.projection == 't' else 't')


def load(par, curve):
    names = ('r_product', 'u_cross') if curve.chart == 'shared' else ('h27t', 'h27w')
    f = par((HERE / (curve.name + '.txt')).read_text().splitlines()[0])
    variables = {str(v): v for v in f.variables()}
    t = par('sieve_first')
    w = par.varhigher('sieve_second', t)
    a = par.varhigher('sieve_scale')
    f = par.substvec(f, [variables[name] for name in names], [t, w])
    assert (int(f.poldegree(t)), int(f.poldegree(w))) == curve.bidegree
    if curve.chart == 'shared':
        decode, core, pair, extras = shared.decode, shared.shared, shared.PAIR, shared.EXTRAS
    else:
        decode, core, pair = h27.scaled, h27.quotient, h27.PAIR
        extras = h27.EXTRAS if curve.chart == 'long' else more.EXTRAS
    extra = next(extra for extra in extras if canonical((*pair, extra))[-1] == curve.orbit)
    g = core(t, w, a).numerator()
    closure = h27.closure_equation(decode(t, w, a), a, extra).numerator()
    rem = closure % g
    assert rem and rem.poldegree(a) == 1
    recovered = -rem.polcoef(0, a) / rem.polcoef(1, a)
    return t, w, a, f, recovered, decode, core, pair, extra


def projection(curve, t, w, f):
    if curve.projection in ('w', 'U'):
        return w, t, f
    if curve.projection == 'lambda':
        degree = int(f.poldegree(t))
        num, den = t * w, 1 + (1 - t) * w
        f = sum(f.polcoef(i, t) * num**i * den**(degree - i) for i in range(degree + 1))
        for guard in (w, w + 1):
            f /= guard ** f.valuation(guard)
        return t, w, f
    return t, w, f


def residue_tables(par, f, a2, x, y, primes, include_scale, mobius):
    dx, dy = map(int, (f.poldegree(x), f.poldegree(y)))
    n, d = a2.numerator(), a2.denominator()
    ax = max(n.poldegree(x), d.poldegree(x))
    for p in primes:
        fp = f * par.Mod(1, p)
        if include_scale:
            np, dp = (h * par.Mod(1, p) for h in (n, d))
            squares = {i * i % p for i in range(p // 2 + 1)}
        allowed = []
        for xx in range(p + 1):
            fibre = fp.polcoef(dx, x) if xx == p else fp.subst(x, xx)
            # Degree drop supplies the projective root y=∞. The zero fibre
            # is also retained, including at primes of bad reduction.
            if fibre.poldegree(y) < dy:
                allowed.append('1')
                continue
            roots = par.polrootsmod(fibre, p)
            if not include_scale:
                allowed.append(str(int(bool(len(roots)))))
                continue
            if mobius:
                # Pull the projective residue back by t = λ w/(1+(1-λ)w).
                # At the base points of this map the scale test is inconclusive.
                ok = False
                u, v = (1, 0) if xx == p else (xx, 1)
                for yy in roots:
                    t_num, t_den = u * yy, v + (v - u) * yy
                    if not t_den and not t_num:
                        ok = True
                    else:
                        nn, dd = (h.subst(x, t_num / t_den) if t_den else h.polcoef(ax, x)
                                  for h in (np, dp))
                        ok = int(par.lift(nn.subst(y, yy) * dd.subst(y, yy))) % p in squares
                    if ok:
                        break
                allowed.append(str(int(ok)))
                continue
            nn, dd = (h.polcoef(ax, x) if xx == p else h.subst(x, xx) for h in (np, dp))
            ok = any(int(par.lift(nn.subst(y, yy) * dd.subst(y, yy))) % p in squares
                     for yy in roots)
            # Product 0 is retained. The rational square can reduce to a
            # point at a zero or pole of the scaling function.
            allowed.append(str(int(ok)))
        yield p, ''.join(allowed)


def simple_pole_possible(par, f, x, y, p):
    """Can the reciprocal projection have valuation one, modulo p²?"""
    dx, dy = map(int, (f.poldegree(x), f.poldegree(y)))
    G0, G1 = f.polcoef(dx, x), f.polcoef(dx-1, x)
    h = G0 * par.Mod(1, p)
    if not h:
        return True
    roots = [int(par.lift(r)) for r in par.polrootsmod(h, p)] if h.poldegree(y) > 0 else []
    tests = [(G0.subst(y, r), G1.subst(y, r), G0.deriv(y).subst(y, r)) for r in roots]
    if h.poldegree(y) < dy:
        tests.append((G0.polcoef(dy, y), G1.polcoef(dy, y), G0.polcoef(dy-1, y)))
    for constant, x_slope, y_slope in tests:
        assert constant % p == 0
        if y_slope % p or bool(constant % (p*p)) == bool(x_slope % p):
            # For u=p*k with k nonzero, c+k*F_u=0 is soluble in k
            # exactly when both terms vanish or both are nonzero.
            return True
    return False


def decode_fibre(par, curve, x0, y0, data):
    t, w, a, _, a2, decode, core, pair, extra = data
    if curve.projection in ('w', 'U'):
        tt, ww = y0, x0
    elif curve.projection == 'lambda':
        den = 1 + (1 - x0) * y0
        if not den:
            return 'guard'
        tt, ww = (x0 * y0) / den, y0
    else:
        tt, ww = x0, y0
    first, second = map(h27.as_fraction, (tt, ww))
    if curve.chart == 'shared':
        if first in (0, 1, -1, Fraction(1, 2), Fraction(-1, 2)) or not shared.chart_valid(first, second):
            return 'guard'
    elif first in (0, 1, -1, Fraction(1, 2)) or not h27.valid_chart(first, second):
        return 'guard'
    try:
        D, N = (h.subst(t, tt) for h in (a2.denominator(), a2.numerator()))
        roots = h27.recover_a2(par, N, D, tt, ww, w, a, extra, decode, core)
    except (ArithmeticError, PariError, ValueError):
        return 'reconstruction-pole'
    if not len(roots):
        return 'no-scale'
    reason = 'nonsquare-scale'
    for root in roots:
        scale = sqrtq(h27.as_fraction(root))
        if not scale:
            continue
        try:
            values = tuple(scale * x for x in decode(first, second, scale * scale))
        except ZeroDivisionError:
            reason = 'pole'
            continue
        if not all(values) or len(set(values)) != 7:
            reason = 'entry-guard'
            continue
        radicands = [1 + x * y for x, y in combinations(values, 2)]
        if all(square(x) for x in radicands):
            print('SEPTUPLE', curve.name, tuple(map(str, values)), flush=True)
            return 'septuple'
        if not all(radicands):
            reason = 'radicand-guard'
            continue
        r5s = [(*sorted(set(range(7)) - {s, *ef}), e) for _, s, ef, _ in pair for e in ef]
        if any(pieces(values, m[3]) for m in pair) or any(
            regular(tuple(values[j] for j in ids)) for ids in [*r5s, extra[1]]
        ):
            reason = 'incidence'
            continue
        reason = 'edge-nonsquare'
    return reason


def search_region(par, curve, t, w, f, a2):
    if curve.chart == 'shared' and curve.orbit == 596 and curve.projection == 'r':
        assert f.subst(t, -t) == f and not (a2.subst(t, -t) - a2).numerator() % f
        return 'nonnegative'
    if curve.chart == 'H27' and curve.bidegree == (8, 8) and curve.projection == 'lambda':
        assert par.substvec(f, [t, w], [w, t]) == f
        expected = a2 * ((w * w - 1) / (t * t - 1)) ** 2
        assert not (par.substvec(a2, [t, w], [w, t]) - expected).numerator() % f
        return 'unit'
    return 'all'


def search(curve, height, maxprime, binary):
    par = Pari()
    par.default('nbthreads', 1)
    par.allocatemem(64 * 1024**2, 512 * 1024**2, silent=True)
    data = load(par, curve)
    region = search_region(par, curve, *data[:2], *data[3:5])
    x, y, f = projection(curve, data[0], data[1], data[3])
    primes = [int(p) for p in S.primerange(2, maxprime + 1)]
    print('START', curve.name, 'height', height, 'projection', curve.projection,
          'degree', f.poldegree(y), 'primes', len(primes), 'region', region, flush=True)
    with NamedTemporaryFile(mode='w+', dir=HERE) as residues, NamedTemporaryFile(mode='w+', dir=HERE) as output:
        for p, bits in residue_tables(par, f, data[4], x, y, primes,
                                      curve.full_genus != curve.quotient_genus, curve.projection == 'lambda'):
            residues.write(f'{p} {bits} {int(simple_pole_possible(par, f, x, y, p))}\n')
        residues.flush()
        run([binary, str(height), str(height), residues.name, region], stdout=output, check=True)
        output.seek(0)
        survivors, roots, flat, septuples = 0, 0, [], 0
        for line in output:
            m, n = map(int, line.split())
            xx = par(m) / n
            survivors += 1
            fibre = f.subst(x, xx)
            if not fibre:
                flat.append(str(xx))
                continue
            if fibre.poldegree(y) <= 0:
                continue
            for yy in par.nfroots(None, fibre):
                roots += 1
                status = decode_fibre(par, curve, xx, yy, data)
                septuples += status == 'septuple'
                print('POINT', curve.name, curve.projection, str(xx), str(yy), status, flush=True)
    assert not flat, (curve.name, 'zero fibre', flat)
    print('DONE', curve.name, 'height', height, 'exact fibres', survivors, 'quotient points', roots,
          'septuples', septuples, flush=True)


def run_job(*args):
    try:
        search(*args)
    except PariError as error:
        raise RuntimeError(str(error)) from None


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, required=True)
    parser.add_argument('--prime', type=int, default=337)
    parser.add_argument('--jobs', type=int, choices=(1, 2, 3), default=1)
    parser.add_argument('--model', action='append', default=[], help='match open model names by substring')
    parser.add_argument('--alternate-projection', action='store_true',
                        help='search a different coordinate from the main §8 height box')
    parser.add_argument('--binary', type=Path, default=HERE / 'projection_sieve')
    args = parser.parse_args()
    if not 1 <= args.height <= 10**9 or not 5 <= args.prime <= 1000:
        parser.error('height or prime bound outside supported range')
    models = [curve for curve in CURVES if curve.name not in EXCLUDED
              and (not args.model or any(key in curve.name for key in args.model))]
    if not models:
        parser.error('no open models match')
    if args.alternate_projection:
        models = [alternate_projection(curve) for curve in models]
    with ProcessPoolExecutor(args.jobs) as tasks:
        work = [tasks.submit(run_job, c, args.height, args.prime, str(args.binary.resolve())) for c in models]
        for result in work:
            result.result()


if __name__ == '__main__':
    main()
