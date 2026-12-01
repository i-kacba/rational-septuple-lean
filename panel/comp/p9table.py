import re, sys
from fractions import Fraction as F
ROOT = sys.argv[1]
txt = open(f'{ROOT}/lit/rs/p9.txt').read()
# rows look like: | 455 | \{-\tfrac{50}{81},... \} | 3 | ...
sx = []
for m in re.finditer(r'\|\s*(\d+)\s*\|\s*\\\{(.*?)\\\}\s*\|', txt):
    body = m.group(2)
    els = []
    for t in re.finditer(r'(-?)\\tfrac\{(\d+)\}\{(\d+)\}|(-?)(\d+)(?=\s*(?:,|$))', body):
        if t.group(2): els.append(F(int(t.group(2)), int(t.group(3))) * (-1 if t.group(1) else 1))
        else: els.append(F(int(t.group(5))) * (-1 if t.group(4) else 1))
    if len(els) == 6: sx.append((int(m.group(1)), frozenset(els)))
print('paper-9 table rows parsed', len(sx))
rows = set()
for line in open(f'{ROOT}/lit/rathbun_2001_sextuples.txt'):
    m = re.match(r'\((\d+)\)\s*\[([^\]]*)\]', line.strip())
    if m:
        s = frozenset(F(t.strip()) for t in m.group(2).split(','))
        rows.add(s); rows.add(frozenset(-x for x in s))
inR = [h for h, s in sx if s in rows]
notR = [h for h, s in sx if s not in rows]
print('in Rathbun:', len(inR), ' not in Rathbun:', len(notR))
print('heights not in Rathbun:', sorted(notR))
print('heights of all:', sorted(h for h, s in sx))
