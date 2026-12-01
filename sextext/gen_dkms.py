"""DKMS-mechanism sextuples {a,b,c,x(T-S),x(T),x(T+S)}/abc for triples with 3S'=O.
Triples: the DKMS t-family (t = p/q, |p|,|q| <= B); extension points from honest/ec.py boxes.
Usage: gen_dkms.py B out.jsonl wi nw
"""
import sys, os, json
from math import gcd
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'honest'))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
import ec
import scout_formulas as sf
from sx import ok6, canon
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt

B, outp, wi, nw = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
ts = sorted({F(s * p, q) for p in range(1, B + 1) for q in range(1, B + 1) if gcd(p, q) == 1 for s in (1, -1)},
            key=lambda t: (max(abs(t.numerator), t.denominator), t))
seen = set()
with open(outp, 'w') as fo:
    for k, t in enumerate(ts):
        if k % nw != wi:
            continue
        try:
            a, b, c = sf.dkms(t)[:3]
        except ZeroDivisionError:
            continue
        if len({a, b, c}) < 3 or 0 in (a, b, c):
            continue
        try:
            alarm(90)
            ex = ec.extensions(a, b, c)
            cancel_alarm()
        except AlarmInterrupt:
            print('timeout', t, flush=True); continue
        except Exception as e:
            cancel_alarm(); print('err', t, repr(e), flush=True); continue
        n = 0
        for d in ex:
            d = F(str(d))
            try:
                f1, f2 = sf.regular_fifths(a, b, c, d)
            except ZeroDivisionError:
                continue
            xs = [a, b, c, d, f1, f2]
            if not ok6(xs):
                continue
            cx = canon(xs)
            if cx in seen:
                continue
            seen.add(cx)
            fo.write(json.dumps({'t': str(t), 'xs': [str(x) for x in xs]}) + '\n'); n += 1
        fo.flush()
        print('t', t, 'ext', len(ex), 'new sextuples', n, flush=True)
