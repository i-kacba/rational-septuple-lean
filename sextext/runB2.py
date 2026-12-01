"""Stage B2: 2-Selmer bounds of the six quintic quotients y^2 = prod_{i!=j}(1+x_i e).
Usage: runB2.py corpus.jsonl out.jsonl wi nw [Hmax]"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fractions import Fraction as F
import descent
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt
inp, outp, wi, nw = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
Hmax = int(sys.argv[5]) if len(sys.argv) > 5 else 10**400
done = set()
import glob as _g
for _fn in _g.glob(os.path.join(os.path.dirname(os.path.abspath(outp)), 'stQ_*.jsonl')):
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
        if r['id'] in done or r['H'] > Hmax:
            continue
        xs = [F(x) for x in r['xs']]
        t = time.time(); res = {'id': r['id'], 'q': []}
        for j in range(6):
            try:
                alarm(200)
                s = descent.selmer(xs[:j] + xs[j + 1:], extra_e=[xs[j]])
                cancel_alarm()
                res['q'].append([s['bound'], s['lower'], s['complete']])
            except AlarmInterrupt:
                res['q'].append('timeout')
            except Exception as e:
                cancel_alarm(); res['q'].append('err ' + repr(e)[:100])
        res['sec'] = round(time.time() - t, 2)
        fo.write(json.dumps(res) + '\n'); fo.flush()
