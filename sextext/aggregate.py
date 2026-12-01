"""Merge stage outputs into sextuples.tsv and print the summary tables used in REPORT.md."""
import json, glob, os, sys, re
from fractions import Fraction as F
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from sx import canon

rows = {}
for l in open(os.path.join(HERE, 'corpus.jsonl')):
    r = json.loads(l); rows[r['id']] = r


def load(pat):
    out = {}
    for fn in glob.glob(os.path.join(HERE, pat)):
        for l in open(fn):
            try:
                d = json.loads(l)
            except Exception:
                continue
            out[d['id']] = d
    return out


A, B, Q, C = load('stA_*.jsonl'), load('stB_*.jsonl'), load('stQ_*.jsonl'), load('ec_*.jsonl')


def fam(r):
    s = r['src']
    for k in ('rathbun', 'dkp2', 'piezas_dk', 'piezas_t', 'dkms_t', 'dkms_gen'):
        if k in s:
            return k
    return 'lit/other'


# known almost-septuples (nearfam census + skoro4)
known7 = set()
try:
    for row in json.load(open(os.path.join(HERE, '..', 'nearfam', 'census.json'))):
        if len(row['entries']) == 7:
            known7.add(canon([F(x) for x in row['entries']]))
except Exception as ex:
    print('nearfam census not loaded', ex)
txt = open(os.path.join(HERE, '..', 'lit', 'skoro4.txt')).read()
for s in re.findall(r"\{([^{}]*)\}", txt):
    els = [x.strip() for x in s.split(",") if x.strip()]
    if len(els) == 7:
        known7.add(canon([F(x) for x in els]))

tsv = open(os.path.join(HERE, 'sextuples.tsv'), 'w')
tsv.write('id\tfamily\tH_digits\tgibbs\tn_R4\tn_R5\tsel_bound_C\trank_lower_C\tsel_bounds_quintic\t'
          'ratpts_extra\ttwisted_7th\tnear_20of21\tec_points\tec_best\tsextuple\n')
stat = defaultdict(Counter)
qstat = defaultdict(Counter)
tagstat = defaultdict(Counter)
near_all = {}
twisted = []
sept = []
for i in sorted(rows):
    r = rows[i]
    if i not in A and i not in B and i not in Q and i not in C:
        continue
    f = fam(r)
    a, b, q, c = A.get(i), B.get(i), Q.get(i), C.get(i)
    selC = '-'
    if b is not None:
        if 'error' in b:
            selC = 'err'
        else:
            selC = str(b['bound']) if b['complete'] else 'inc>=%d' % b['bound']
            if b['complete']:
                stat[f][b['bound']] += 1
                if a is not None:
                    tagstat[('gibbs' if a['gibbs'] else 'nonreg', f == 'rathbun')][b['bound']] += 1
                    tagstat[('n5=%d' % a['n5'],)][b['bound']] += 1
    qb = '-'
    if q is not None:
        bs = [x[0] if isinstance(x, list) and x[2] else ('inc' if isinstance(x, list) else 'x') for x in q['q']]
        qb = ','.join(map(str, bs))
        for x in bs:
            qstat[f][x] += 1
    extra = tw = nr = '-'
    if a is not None:
        ex = [cc for cc in a['C'] if cc['nsq'] < 6]
        extra = str(len(ex))
        tws = [cc for cc in a['C'] if 'twist' in cc]
        tw = ';'.join('%s(d=%s)' % (cc['e'], cc['twist']) for cc in tws) or '0'
        twisted += [(i, cc) for cc in tws]
        nrs = []
        for n in a['near']:
            xs = [F(x) for x in r['xs']]
            S7 = canon(xs + [F(n['e'])])
            known = S7 in known7
            near_all.setdefault(S7, (i, n, known))
            nrs.append('%s[%s]' % (n['e'], 'known' if known else 'NEW'))
            if n['full']:
                sept.append((i, n))
        nr = ';'.join(nrs) or '0'
    ecp = ecb = '-'
    if c is not None:
        ok = [s for s in c['scans'] if 'npts' in s]
        ecp = str(sum(s['npts'] for s in ok))
        ecb = str(max([s['best'] for s in ok] + [0]))
        for s in ok:
            for h in s['hits']:
                xs = [F(x) for x in r['xs']]
                S7 = canon(xs + [F(h[0])])
                near_all.setdefault(S7, (i, {'e': h[0], 'via': 'ec'}, S7 in known7))
    tsv.write('\t'.join([str(i), f, str(len(str(r['H']))), str(a['gibbs']) if a else '-', str(a['n4']) if a else '-',
                         str(a['n5']) if a else '-', selC, str(b['lower']) if b and 'lower' in b else '-', qb,
                         extra, tw, nr, ecp, ecb, ' '.join(r['xs'])]) + '\n')
tsv.close()

print('== 2-Selmer bound of J(C_X), complete runs, by family')
for f in sorted(stat):
    tot = sum(stat[f].values())
    print(f, tot, sorted(stat[f].items()))
print('== by Gibbs regularity (rathbun? flag)')
for k in sorted(tagstat, key=str):
    print(k, sum(tagstat[k].values()), sorted(tagstat[k].items()))
print('== quintic quotient bounds by family')
for f in sorted(qstat):
    print(f, sum(qstat[f].values()), sorted(qstat[f].items(), key=str))
print('== near-septuples (20/21) found:', len(near_all), 'new:', sum(1 for v in near_all.values() if not v[2]))
for k, v in near_all.items():
    if not v[2]:
        print('NEW', v[0], v[1], [str(x) for x in k])
print('== twisted 7th elements:', len(twisted))
for t in twisted:
    print(t[0], t[1], rows[t[0]]['xs'])
print('== septuples:', sept)
print('rows with any stage:', len(set(A) | set(B) | set(Q) | set(C)), 'A', len(A), 'B', len(B), 'Q', len(Q), 'EC', len(C))
