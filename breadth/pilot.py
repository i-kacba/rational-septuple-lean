"""Breadth pilot over height-ordered triple sign classes."""
import argparse
from itertools import combinations
import json
from math import gcd, lcm
from multiprocessing import Pool
import random
from time import monotonic, process_time

from cysignals.alarm import AlarmInterrupt, alarm, cancel_alarm
from cypari2 import Pari
from gmpy2 import is_square, isqrt, mpq
from lattice import certified_ellipsoid, log_upper
from sage.libs.eclib.interface import mwrank_EllipticCurve, mwrank_MordellWeil

pari = Pari()
O = pari([0])
minimal_model = pari('(E)->{my(v,F); F=ellminimalmodel(E,&v); [F,v]}')
BOUND = 10**7
SAT = 50
TIMEOUT = 2
EFFORT = 0


def height(d):
    return max(abs(d.numerator), d.denominator)


def isqrtq(q):
    return q >= 0 and is_square(q.denominator) and is_square(q.numerator)


def check(xs):
    return all(isqrtq(x*y + 1) for x, y in combinations(xs, 2))


def canon(xs):
    xs = tuple(sorted(xs))
    return min(xs, tuple(-x for x in xs[::-1]))


def P(q):
    return pari(int(q.numerator)) / int(q.denominator)


def extension_points(triple):
    a, b, c = triple
    h = a*b*c
    S = a+b+c
    A = a*b+a*c+b*c
    # In the d=x/(abc) coordinate, primitive homogeneous duplication forms.
    coeffs = [h*h, -2*h*S, -8*h, S*S-4*A, 4*h*h, 4*h*A, 4*h*S, 4*h]
    D = lcm(*(int(q.denominator) for q in coeffs))
    ints = [int(q*D) for q in coeffs]
    G = gcd(*ints)
    C = max(sum(abs(x) for x in ints[:4]), sum(abs(x) for x in ints[4:])) // G
    # PARI's ellheight is lim h(x([2^n]P))/4^n. The coefficient norm bounds the
    # additive height loss at each doubling, and hence the geometric series.
    target = log_upper(BOUND) + log_upper(C)/3
    scale = lcm(*(int(q.denominator) for q in (a*b, a*c, b*c, h)))
    k = scale*scale
    roots = [int(q*k) for q in (a*b, a*c, b*c)]
    u, v, w = roots
    E0 = pari.ellinit([0, u+v+w, 0, u*v+u*w+v*w, u*v*w])
    E, change = minimal_model(E0)
    P0 = pari.ellchangepoint([0, int(h*scale**3)], change)
    if EFFORT:
        pair_roots = [a*b+1, a*c+1, b*c+1]
        sy = mpq(1)
        for q in pair_roots:
            sy *= mpq(isqrt(q.numerator), isqrt(q.denominator))
        S0 = pari.ellchangepoint([k, int(sy*scale**3)], change)
        result = pari.ellrank(E, EFFORT, [P0, S0])
    else:
        result = pari.ellrank(E)
    r, R, _, gens = result
    r, R = int(r), int(R)
    if EFFORT and r != R:
        em = mwrank_EllipticCurve([int(E[i]) for i in range(5)])
        em.two_descent(verbose=False)
        if em.certain():
            r = R = int(em.rank())
            gens = [pari([pari(int(x))/int(z), pari(int(y))/int(z)]) for x, y, z in em.gens()]
    if len(gens):
        # PARI's saturation removes small prime divisors of the index.
        gens = pari.ellsaturation(E, gens, SAT)
    certified = r == R == len(gens)
    if certified and len(gens):
        mw = mwrank_MordellWeil(mwrank_EllipticCurve([int(E[i]) for i in range(5)]),
                               verbose=False, pp=0)
        projective = []
        for x, y in gens:
            z = lcm(int(x.denominator()), int(y.denominator()))
            projective.append([int(x*z), int(y*z), z])
        mw.process(projective, saturation_bound=0)
        certified, _, _ = mw.saturate()
        if certified:
            gens = [pari([pari(int(x))/int(z), pari(int(y))/int(z)]) for x, y, z in mw.points()]
            assert len(gens) == r
    torsion = pari.elltors(E)
    shifts = [P0]
    for g, o in zip(torsion[2], torsion[1]):
        order = int(o)
        if order == 2:
            continue
        step = pari.ellmul(E, g, 2)
        shifts = [pari.elladd(E, p, pari.ellmul(E, step, j))
                  for p in shifts for j in range(order // gcd(order, 2))]

    n = len(gens)
    vecs = certified_ellipsoid(pari, E, list(gens), P0, target) if n else [()]

    out = set()

    def add(d):
        if d and d not in triple and height(d) <= BOUND and d not in out:
            if all(isqrtq(t*d+1) for t in triple):
                out.add(d)

    for t in triple:
        add(-1/t)
    doubles = [pari.ellmul(E, g, 2) for g in gens]
    multiples = [{0: O} for _ in doubles]
    d_scale = P(h)*k
    for vec in vecs:
        Q = O
        for g, m, j in zip(doubles, multiples, vec):
            if j:
                if j not in m:
                    m[j] = pari.ellmul(E, g, j)
                Q = pari.elladd(E, Q, m[j])
        for shift in shifts:
            X = pari.elladd(E, shift, Q)
            if len(X) > 1:
                d = (X[0]*change[0]**2 + change[1])/d_scale
                if max(abs(d.numerator()), d.denominator()) <= BOUND:
                    add(mpq(str(d)))
    return (r, R, n, bool(certified)), len(vecs) * len(shifts), out


def evaluate(item):
    i, line = item
    tic = process_time()
    start = monotonic()
    t = tuple(map(mpq, line.split()))
    try:
        alarm(TIMEOUT)
        rank, points, ext = extension_points(t)
        cancel_alarm()
    except AlarmInterrupt:
        cancel_alarm()
        return i, process_time()-tic, monotonic()-start, 'timeout', 0, 0, [], [], []
    except Exception as exc:
        cancel_alarm()
        return i, process_time()-tic, monotonic()-start, 'error:' + str(exc), 0, 0, [], [], []
    ext = sorted(ext)
    adj = {x: {y for y in ext if x < y and isqrtq(x*y+1)} for x in ext}
    six, seven, near = set(), set(), set()
    for x, nx in adj.items():
        for y in nx:
            shared = nx & adj[y]
            for z in shared:
                S = canon(t + (x, y, z))
                assert check(S) and len(set(S)) == 6 and all(S)
                six.add(S)
                for w in shared & adj[z]:
                    S = canon(t + (x, y, z, w))
                    assert check(S) and len(set(S)) == 7 and all(S)
                    seven.add(S)
    # Any 4-set with exactly one missing edge has an edge whose endpoints
    # are joined to both remaining vertices. Those two are the missing pair.
    undirected = {x: ys.copy() for x, ys in adj.items()}
    for x, ys in adj.items():
        for y in ys:
            undirected[y].add(x)
    for x, nx in adj.items():
        for y in nx:
            common = undirected[x] & undirected[y]
            for z, w in combinations(sorted(common), 2):
                if w not in adj[z]:
                    near.add((canon(t + (x, y, z, w)), int((z*w+1).numerator)))
    serial = lambda sets: [list(map(str, xs)) for xs in sorted(sets)]
    return (i, process_time()-tic, monotonic()-start, rank, points, len(ext),
            serial(six), serial(seven), [[list(map(str, v)), n] for v, n in sorted(near)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('triples')
    parser.add_argument('mode', choices=['random1', 'first10', 'smoke', 'ids'])
    parser.add_argument('out')
    parser.add_argument('--workers', type=int, default=5)
    parser.add_argument('--timeout', type=int, default=2)
    parser.add_argument('--limit', type=int)
    parser.add_argument('--ids')
    parser.add_argument('--effort', type=int, default=0)
    args = parser.parse_args()
    global TIMEOUT, EFFORT
    TIMEOUT = args.timeout
    EFFORT = args.effort
    pari.allocatemem(8*10**6, 256*10**6)
    # Pass settings as inherited state so macOS' default spawn cannot reset
    # the configured per-triple timeout.
    from multiprocessing import get_context
    lines = open(args.triples).read().splitlines()
    n = len(lines)
    if args.mode == 'random1':
        ids = sorted(random.Random(20261201).sample(range(n), n//100))
    elif args.mode == 'first10':
        ids = list(range(n//10))
    elif args.mode == 'ids':
        ids = list(map(int, open(args.ids)))
    else:
        ids = list(range(min(n, 100)))
    if args.limit is not None:
        ids = ids[:args.limit]
    t0 = monotonic()
    print(f'{args.mode}: {len(ids)}/{n} triples, {args.workers} workers, timeout {TIMEOUT}s', flush=True)
    with get_context('fork').Pool(args.workers) as pool, open(args.out, 'w', buffering=1) as out:
        for j, r in enumerate(pool.imap_unordered(evaluate, ((i, lines[i]) for i in ids), 8), 1):
            print(json.dumps(r), file=out)
            if r[7]:
                from fractions import Fraction
                for xs in r[7]:
                    assert check(tuple(map(Fraction, xs)))
                    print('SEPTUPLE', xs, flush=True)
            if j % 500 == 0 or j == len(ids):
                print(f'{j}/{len(ids)} in {monotonic()-t0:.1f}s', flush=True)


if __name__ == '__main__':
    main()
