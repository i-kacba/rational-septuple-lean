"""Stage C: triple-coset search for 7th elements.
For a sextuple X and a triple T={a,b,c} in X, every 7th element e is X(T')/abc for a point
T' = P0 + 2Q on E_T: V^2 = (U+bc)(U+ac)(U+ab), P0 = (0, abc) (CONTEXT fact 4).  We take a saturated
Mordell-Weil basis (ellrank + ellsaturation), enumerate Q = sum n_i G_i + tau by canonical height
(qfminim on the height matrix, bound HB) and test all six conditions exactly for each e.
Two disjoint triples per sextuple (lowest-height three and the complement).
Usage: ecscan.py corpus.jsonl ids.txt out.jsonl wi nw HB
"""
import sys, os, json, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from sx import is_sq, septuple_ok
import descent
from descent import pari
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt

inp, idf, outp, wi, nw, HB = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
want = [int(x) for x in open(idf).read().split()]
want = set(want[wi::nw])
P = lambda q: pari(f'{q.numerator}/{q.denominator}')


def scan_triple(xs, tri, HB):
    a, b, c = (xs[i] for i in tri)
    e1, e2, e3 = a * b, a * c, b * c
    E = pari.ellinit([0, P(e1 + e2 + e3), 0, P(e1 * e2 + e1 * e3 + e2 * e3), P(e1 * e2 * e3)])
    h = a * b * c
    P0 = [pari(0), P(h)]
    rk = pari.ellrank(E)
    gens = list(rk[3])
    if gens:
        gens = list(pari.ellsaturation(E, gens, 100))
    tors = pari.elltors(E)
    tpts = [pari('[0]')]
    for g, o in zip(list(tors[2]), list(tors[1])):
        new = []
        for p in tpts:
            q = p
            for _ in range(int(o)):
                new.append(q); q = pari.elladd(E, q, g)
        tpts = new
    vecs = [[0] * len(gens)]
    if gens:
        Hm = pari.ellheightmatrix(E, gens)
        mv = pari.qfminim(Hm, HB, 10**6, 2)
        for v in list(mv[2]):
            v = [int(t) for t in v]
            vecs.append(v); vecs.append([-t for t in v])
    seen = set(); hits = []; best = 0; npts = 0
    for v in vecs:
        Q = pari('[0]')
        for n, g in zip(v, gens):
            if n:
                Q = pari.elladd(E, Q, pari.ellmul(E, g, n))
        for tau in tpts:
            T = pari.elladd(E, P0, pari.ellmul(E, pari.elladd(E, Q, tau), 2))
            if len(T) == 1:
                continue
            e = F(str(T[0])) / h
            if e == 0 or e in seen:
                continue
            seen.add(e); npts += 1
            ns = sum(1 for x in xs if is_sq(1 + x * e) or 1 + x * e == 0)
            if ns >= 5 and e not in xs:
                hits.append([str(e), ns])
                if ns == 6:
                    print('SEPTUPLE?', [str(x) for x in xs], e, septuple_ok(xs + [e]), flush=True)
            best = max(best, ns)
    return {'tri': tri, 'rank': [int(rk[0]), int(rk[1])], 'ngens': len(gens), 'npts': npts, 'best': best, 'hits': hits}


with open(outp, 'a') as fo:
    for line in open(inp):
        r = json.loads(line)
        if r['id'] not in want:
            continue
        xs = [F(x) for x in r['xs']]
        t0 = time.time()
        res = {'id': r['id'], 'scans': []}
        try:
            ps = descent.primes_of(xs)
            pari.addprimes(ps)
        except Exception:
            ps = []
        order = sorted(range(6), key=lambda i: max(abs(xs[i].numerator), xs[i].denominator))
        for tri in (sorted(order[:3]), sorted(order[3:])):
            try:
                alarm(240)
                res['scans'].append(scan_triple(xs, tri, HB))
                cancel_alarm()
            except AlarmInterrupt:
                res['scans'].append({'tri': tri, 'error': 'timeout'})
            except Exception as ex:
                cancel_alarm(); res['scans'].append({'tri': tri, 'error': repr(ex)[:150]})
        if ps:
            pari.removeprimes(ps)
        res['sec'] = round(time.time() - t0, 1)
        fo.write(json.dumps(res) + '\n'); fo.flush()
