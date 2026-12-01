# Height distribution of every rational point the refl/regconf plane sweeps recorded ('pairs': [[x, y], ...]).
import re, sys, glob, ast, math
from fractions import Fraction as F
from collections import Counter
files = sys.argv[1:]
hs = []; nrows = 0; bounds = Counter()
for fn in files:
    for line in open(fn, errors='replace'):
        m = re.search(r"\{'height': (\d+).*'pairs': (\[.*?\]\]|\[\])", line)
        if not m: continue
        nrows += 1; bounds[int(m.group(1))] += 1
        try: pairs = ast.literal_eval(m.group(2))
        except Exception: continue
        for p in pairs:
            try: x = F(p[0])
            except Exception: continue
            hs.append(max(abs(x.numerator), x.denominator))
print('rows', nrows, 'search bounds', dict(bounds))
print('points', len(hs))
c = Counter()
for h in hs: c[10**math.ceil(math.log10(h)) if h > 1 else 1] += 1
print('points by height decade (<=10^k):', dict(sorted(c.items())))
print('max point height', max(hs) if hs else None)
