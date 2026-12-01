"""Follow-ups (run on compute-host).
  lower   : rank lower bounds for J(C_X) using every extra rational point of C_X found in stage A
            (delta-independence in J(Q)/2J(Q)); output lower.jsonl
  near    : 2-Selmer bounds for the quintuples underlying known 20/21 sets (nearfam census) and for
            their two sextuples; output nearq.jsonl
Usage: followup.py lower|near
"""
import sys, os, json, glob
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import descent as D
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt

mode = sys.argv[1]
if mode == 'lower':
    rows = {}
    for l in open(os.path.join(HERE, 'corpus.jsonl')):
        r = json.loads(l); rows[r['id']] = r
    with open(os.path.join(HERE, 'lower.jsonl'), 'w') as fo:
        for fn in glob.glob(os.path.join(HERE, 'stA_*.jsonl')):
            for l in open(fn):
                try:
                    a = json.loads(l)
                except Exception:
                    continue
                es = [F(c['e']) for c in a['C']]
                if not es:
                    continue
                xs = [F(x) for x in rows[a['id']]['xs']]
                try:
                    alarm(200)
                    s = D.selmer(xs, extra_e=es)
                    cancel_alarm()
                except (AlarmInterrupt, Exception) as ex:
                    cancel_alarm(); continue
                fo.write(json.dumps({'id': a['id'], 'bound': s['bound'], 'complete': s['complete'],
                                     'lower': s['lower'], 'npts': len(es)}) + '\n'); fo.flush()
elif mode == 'near':
    census = json.load(open(os.path.join(HERE, '..', 'nearfam', 'census.json')))
    with open(os.path.join(HERE, 'nearq.jsonl'), 'w') as fo:
        for row in census:
            xs = [F(x) for x in row['entries']]
            if len(xs) != 7 or len(row['failures']) != 1:
                continue
            u, v = row['failures'][0]
            Q = [x for k, x in enumerate(xs) if k not in (u, v)]
            res = {'id': row['id']}
            try:
                alarm(300)
                s = D.selmer(Q, extra_e=[xs[u], xs[v]])
                res['quint'] = [s['bound'], s['lower'], s['complete']]
                res['sext'] = []
                for w in (u, v):
                    s6 = D.selmer(Q + [xs[w]])
                    res['sext'].append([s6['bound'], s6['complete']])
                cancel_alarm()
            except AlarmInterrupt:
                res['error'] = 'timeout'
            except Exception as ex:
                cancel_alarm(); res['error'] = repr(ex)[:100]
            fo.write(json.dumps(res) + '\n'); fo.flush()
