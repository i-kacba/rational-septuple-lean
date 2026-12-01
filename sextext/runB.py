"""Stage B driver: 2-Selmer bound of J(C_X) for corpus rows.  Usage: runB.py corpus.jsonl out.jsonl wi nw [src-filter] [Hmax]"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fractions import Fraction as F
import descent
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt
inp, outp, wi, nw = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
filt = sys.argv[5] if len(sys.argv) > 5 and sys.argv[5] != '-' else None
Hmax = int(sys.argv[6]) if len(sys.argv) > 6 else 10**400
done = set()
import glob as _g
for _fn in _g.glob(os.path.join(os.path.dirname(os.path.abspath(outp)), 'stB_*.jsonl')):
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
        if r['id'] in done or r['H'] > Hmax or (filt and not any(s.startswith(filt) for s in r['src'])):
            continue
        t = time.time()
        try:
            alarm(300)
            res = descent.selmer([F(x) for x in r['xs']])
            cancel_alarm()
        except AlarmInterrupt:
            res = {'error': 'timeout'}
        except Exception as e:
            cancel_alarm(); res = {'error': repr(e)[:200]}
        res['id'] = r['id']; res['src'] = r['src']; res['sec'] = round(time.time() - t, 2)
        res.pop('S', None) if res.get('S') and len(res['S']) > 60 else None
        fo.write(json.dumps(res) + '\n'); fo.flush()
