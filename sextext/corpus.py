"""Build the deduplicated sextuple corpus (up to global sign) with origin tags.

Output: corpus.jsonl, one row per sign class:
  {"id": int, "xs": [6 str, canonical sign], "src": [origin tags], "H": max |num|,|den|}
Sources: Rathbun 2001 (lit), scout_formulas lists (Gibbs, Dujella, DKP square-denominator,
almost-septuple sub-sextuples), honest/dk (Piezas / Dujella-Kazalicki variety, 128k rows),
honest/dkp2_{out,deep}.jsonl (DKP two-parameter family), boundary_seeds.json,
dkms.jsonl / piezas_t (generated here by gen_dkms.py if present).
Every row is re-checked exactly (6 distinct nonzero, 15 squares) before it is kept.
"""
import json, re, sys, os, glob
from fractions import Fraction as F
from math import isqrt
from itertools import combinations

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scout_formulas as sf


from sx import is_sq, ok6, canon


rows = {}
bad = 0


def add(xs, tag):
    global bad
    xs = [F(x) for x in xs]
    if not ok6(xs):
        bad += 1
        return
    c = canon(xs)
    r = rows.get(c)
    if r is None:
        rows[c] = {tag}
    else:
        r.add(tag)


# Rathbun 2001
for line in open(os.path.join(ROOT, 'lit/rathbun_2001_sextuples.txt')):
    m = re.search(r'\[([^\]]+)\]', line)
    if m:
        try:
            xs = [F(s.strip()) for s in m.group(1).split(',')]
        except Exception:
            continue
        add(xs, 'rathbun')
# literature lists
for name in ['GIBBS_1999', 'MIXED_SIGN_DUJELLA_2009', 'SQUARE_DENOM']:
    for t in getattr(sf, name):
        add(t.split(), 'lit_' + name.lower())
for q, u, v in sf.ALMOST_SEPTUPLES:
    add(q.split() + [u], 'almost7_sub')
    add(q.split() + [v], 'almost7_sub')
# Piezas / DK variety (honest/dkgen.py)
for fn in sorted(glob.glob(os.path.join(ROOT, 'honest/dk/dk_sext_*.txt'))):
    for line in open(fn):
        p = line.split()
        if len(p) == 7:
            add(p[1:], 'piezas_dk')
# DKP two-parameter family
for fn in ['honest/dkp2_out.jsonl', 'honest/dkp2_deep.jsonl']:
    for line in open(os.path.join(ROOT, fn)):
        d = json.loads(line)
        for q in d['quintuples']:
            for e in q['exts']:
                add(q['quint'] + [e], 'dkp2')
# boundary seeds (Rathbun-derived, tag only)
for s in json.load(open(os.path.join(ROOT, 'boundary_seeds.json'))):
    add(s['S'], 'boundary_seed')
# one-parameter families
for p in range(1, 41):
    for q in range(1, 41):
        from math import gcd
        if gcd(p, q) != 1:
            continue
        for t in (F(p, q), F(-p, q)):
            for fam, fn in (('dkms_t', sf.dkms), ('piezas_t', sf.piezas)):
                try:
                    add(fn(t), fam)
                except ZeroDivisionError:
                    pass
# generated DKMS-mechanism sextuples
gen = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dkms_gen.jsonl')
if os.path.exists(gen):
    for line in open(gen):
        d = json.loads(line)
        add(d['xs'], 'dkms_gen')

out = []
for i, (c, tags) in enumerate(sorted(rows.items(), key=lambda kv: max(max(abs(x.numerator), x.denominator) for x in kv[0]))):
    H = max(max(abs(x.numerator), x.denominator) for x in c)
    out.append({'id': i, 'xs': [str(x) for x in c], 'src': sorted(tags), 'H': H})
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'corpus.jsonl'), 'w') as f:
    for r in out:
        f.write(json.dumps(r) + '\n')
from collections import Counter
cnt = Counter()
for r in out:
    for t in r['src']:
        cnt[t] += 1
print('classes', len(out), 'rejected', bad)
print(dict(cnt))
