"""Twisted points on the open regconf §8 double-Piezas curves.

regconf's projection sieve keeps only plane points whose scale A (= square of the common scale) is a
square residue. Plane points with a NONSQUARE rational scale A lift to Diophantine septuples over the
quadratic field Q(sqrt A) of the form x_i = sqrt(A) * y_i with rational y_i (radicands 1 + A y_i y_j in
Q^2 or A*Q^2). This script reruns the plane sieve WITHOUT the scale test and decodes every rational plane
point: reason 'twisted-septuple' = ordinary septuple over Q(sqrt A); 'SEPTUPLE' if A is a square.

Run from numfield/: ../venv/bin/python -I twisted_sieve.py --height H [--model substr]
(needs ./projection_sieve_bin compiled from ../regconf/projection_sieve.cpp on this machine).
"""
import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import NamedTemporaryFile

HERE = Path(__file__).resolve().parent
REG = HERE.parent / "regconf"
sys.path.insert(0, str(REG))

import sympy as S  # noqa: E402
from cypari2 import Pari  # noqa: E402

import double_piezas_sieve as ds  # noqa: E402
import superpositions_h27_closures as h27  # noqa: E402


def core(par, q):
    q = Fraction(q)
    return int(par.core(q.numerator * q.denominator)) if q else 0


def decode_twisted(par, curve, x0, y0, data):
    t, w, a, _, a2, decode, core_fn, pair, extra = data
    if curve.projection in ('w', 'U'):
        tt, ww = y0, x0
    elif curve.projection == 'lambda':
        den = 1 + (1 - x0) * y0
        if not den:
            return 'guard', None
        tt, ww = (x0 * y0) / den, y0
    else:
        tt, ww = x0, y0
    first, second = map(h27.as_fraction, (tt, ww))
    if curve.chart == 'shared':
        if first in (0, 1, -1, Fraction(1, 2), Fraction(-1, 2)) or not ds.shared.chart_valid(first, second):
            return 'guard', None
    elif first in (0, 1, -1, Fraction(1, 2)) or not h27.valid_chart(first, second):
        return 'guard', None
    try:
        D, N = (h.subst(t, tt) for h in (a2.denominator(), a2.numerator()))
        roots = h27.recover_a2(par, N, D, tt, ww, w, a, extra, decode, core_fn)
    except Exception:
        return 'reconstruction-pole', None
    if not len(roots):
        return 'no-scale', None
    best = ('entry-guard', None)
    for root in roots:
        A = h27.as_fraction(root)
        if not A:
            continue
        try:
            y = [Fraction(str(v)) for v in decode(first, second, A)]
        except ZeroDivisionError:
            continue
        if not all(y) or len(set(y)) != 7:
            continue
        dA = core(par, A)
        cls = [core(par, 1 + A * u * v) for u, v in combinations(y, 2)]
        info = dict(A=str(A), core=dA, y=[str(v) for v in y], classes=cls)
        if all(c in (0, 1, dA) for c in cls):
            return ('SEPTUPLE' if dA == 1 else 'twisted-septuple'), info
        best = ('twisted-near', info)
    return best


def search(curve, height, maxprime, binary):
    par = Pari()
    par.default('nbthreads', 1)
    par.allocatemem(64 * 1024**2, 512 * 1024**2, silent=True)
    data = ds.load(par, curve)
    region = ds.search_region(par, curve, *data[:2], *data[3:5])
    x, y, f = ds.projection(curve, data[0], data[1], data[3])
    primes = [int(p) for p in S.primerange(2, maxprime + 1)]
    print('START', curve.name, 'height', height, 'projection', curve.projection, flush=True)
    with NamedTemporaryFile(mode='w+', dir=HERE) as residues, NamedTemporaryFile(mode='w+', dir=HERE) as output:
        for p, bits in ds.residue_tables(par, f, data[4], x, y, primes, False, curve.projection == 'lambda'):
            residues.write(f'{p} {bits} {int(ds.simple_pole_possible(par, f, x, y, p))}\n')
        residues.flush()
        run([binary, str(height), str(height), residues.name, region], stdout=output, check=True)
        output.seek(0)
        counts = {}
        for line in output:
            m, n = map(int, line.split())
            xx = par(m) / n
            fibre = f.subst(x, xx)
            if not fibre or fibre.poldegree(y) <= 0:
                continue
            for yy in par.nfroots(None, fibre):
                status, info = decode_twisted(par, curve, xx, yy, data)
                counts[status] = counts.get(status, 0) + 1
                if status != 'guard':
                    print('POINT', curve.name, str(xx), str(yy), status, info if info else '', flush=True)
    print('DONE', curve.name, 'height', height, counts, flush=True)


def main():
    ap = ArgumentParser()
    ap.add_argument('--height', type=int, required=True)
    ap.add_argument('--prime', type=int, default=337)
    ap.add_argument('--jobs', type=int, default=3)
    ap.add_argument('--model', action='append', default=[])
    ap.add_argument('--binary', default=str(HERE / 'projection_sieve_bin'))
    args = ap.parse_args()
    models = [c for c in ds.CURVES if c.name not in ds.EXCLUDED
              and (not args.model or any(k in c.name for k in args.model))]
    with ProcessPoolExecutor(args.jobs) as pool:
        for r in [pool.submit(search, c, args.height, args.prime, args.binary) for c in models]:
            r.result()


if __name__ == '__main__':
    main()
