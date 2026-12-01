"""Stage A: cheap per-sextuple scan.
For every corpus row:
  tags   gibbs (P6(X)=0 or P6(-X)=0), n4 (# regular sub-quadruples), n5 (# regular sub-quintuples)
  C      ratpoints on y^2 = prod(1+x_i e) to bound B6; every extra point e (not 0, not Weierstrass)
         is classified: nsq = #{i : 1+x_i e square}, twist = all six 1+x_i e in one square class d!=1
  C^(j)  ratpoints on the six quintic quotients y^2 = prod_{i!=j}(1+x_i e) to bound B5; a point
         with all five factors square gives a 7-set with >= 20/21 (septuple if 1+x_j e square too)
Usage: stageA.py corpus.jsonl out.jsonl wi nw B6 B5 [Hmax]
"""
import sys, os, json, time
from fractions import Fraction as F
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..'))
import scout_formulas as sf
from sx import is_sq, septuple_ok
import cypari2
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt
pari = cypari2.Pari()
pari.allocatemem(800 * 10**6)
pari.default('parisizemax', 3 * 10**9)

inp, outp, wi, nw, B6, B5 = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
Hmax = int(sys.argv[7]) if len(sys.argv) > 7 else 10**400

Q4 = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]
Q5 = [(0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3), (0, 2, 3, 1, 4), (0, 2, 4, 1, 3), (0, 3, 4, 1, 2),
      (1, 2, 3, 0, 4), (1, 2, 4, 0, 3), (1, 3, 4, 0, 2), (2, 3, 4, 0, 1)]


def tags(xs):
    g = sf.P6(xs) == 0 or sf.P6([-x for x in xs]) == 0
    n4 = sum(1 for q in combinations(xs, 4) if any(sf.R4(*(q[i] for i in p)) == 0 for p in Q4))
    n5 = sum(1 for q in combinations(xs, 5) if any(sf.R5(*(q[i] for i in p)) == 0 for p in Q5))
    return g, n4, n5


def sqfree_class(q):
    """Square class of nonzero rational q as a squarefree integer (sign included)."""
    n = q.numerator * q.denominator
    return int(pari.core(n))


def curve(xs):
    # y^2 = prod(1+x_i e)  <=>  (y*D)^2 = D * prod(n_i e + d_i),  D = prod d_i
    D = 1
    p = pari('1')
    for x in xs:
        D *= x.denominator
        p = p * pari(f'({x.numerator}*e+{x.denominator})')
    return p * D


def points(xs, B):
    r = pari.hyperellratpoints(curve(xs), B)
    out = []
    for P in r:
        if len(P) != 2:
            continue
        e = F(str(P[0])); y = P[1]
        if e == 0 or y == 0:
            continue
        out.append(e)
    return sorted(set(out), key=lambda q: (max(abs(q.numerator), q.denominator), q))


done = set()
import glob as _g
for _fn in _g.glob(os.path.join(os.path.dirname(os.path.abspath(outp)), 'stA_*.jsonl')):
    for l in open(_fn):
        try:
            done.add(json.loads(l)['id'])
        except Exception:
            pass
with open(outp, 'a') as fo:
    for k, line in enumerate(open(inp)):
        if k % nw != wi:
            continue
        r = json.loads(line)
        if r['H'] > Hmax or r['id'] in done:
            continue
        xs = [F(x) for x in r['xs']]
        t0 = time.time()
        res = {'id': r['id']}
        res['gibbs'], res['n4'], res['n5'] = tags(xs)
        extra = []
        try:
            alarm(120)
            pts = points(xs, B6)
            cancel_alarm()
            res['B6'] = B6
        except AlarmInterrupt:
            pts = []; res['B6'] = 'timeout'
        except cypari2.PariError:
            cancel_alarm(); pts = []; res['B6'] = 'pari-error'
        for e in pts:
            v = [1 + x * e for x in xs]
            nsq = sum(1 for z in v if z == 0 or is_sq(z))
            cls = {sqfree_class(z) for z in v if z != 0}
            rec = {'e': str(e), 'nsq': nsq, 'cls': sorted(cls)}
            if nsq == 6 and e not in xs:
                rec['SEPTUPLE'] = septuple_ok(xs + [e])
                print('SEPTUPLE?', r['id'], r['xs'], e, rec['SEPTUPLE'], flush=True)
            if len(cls) == 1 and nsq < 6 and all(z != 0 for z in v):
                rec['twist'] = sorted(cls)[0]
            extra.append(rec)
        res['C'] = extra
        near = []
        q5s = []
        for j in range(6):
            ys = xs[:j] + xs[j + 1:]
            try:
                alarm(60)
                pts = points(ys, B5)
                cancel_alarm()
            except AlarmInterrupt:
                q5s.append('timeout'); continue
            except cypari2.PariError:
                cancel_alarm(); q5s.append('pari-error'); continue
            q5s.append(len(pts))
            for e in pts:
                if e == xs[j] or e in xs:
                    continue
                v = [1 + x * e for x in ys]
                if all(z == 0 or is_sq(z) for z in v):
                    full = is_sq(1 + xs[j] * e) or 1 + xs[j] * e == 0
                    near.append({'j': j, 'e': str(e), 'full': full})
                    if full:
                        print('SEPTUPLE?', r['id'], r['xs'], e, septuple_ok(xs + [e]), flush=True)
        res['B5'] = B5
        res['q5'] = q5s
        res['near'] = near
        res['sec'] = round(time.time() - t0, 2)
        fo.write(json.dumps(res) + '\n'); fo.flush()
