# Height statistics for the computational-strategist panel note.
import json, re, math, sys
from fractions import Fraction as F
from math import isqrt, log10, log
ROOT = sys.argv[1] if len(sys.argv) > 1 else '.'

def ht(x): return max(abs(x.numerator), x.denominator)
def issq(n): return n >= 0 and isqrt(n)**2 == n

# ---------- Rathbun corpus ----------
rows = []
for line in open(f'{ROOT}/lit/rathbun_2001_sextuples.txt'):
    m = re.match(r'\((\d+)\)\s*\[([^\]]*)\]\s*(.*)$', line.strip())
    if not m: continue
    xs = [F(s.strip()) for s in m.group(2).split(',')]
    rows.append((xs, m.group(3)))
print('Rathbun rows', len(rows))
H = sorted(max(ht(x) for x in xs) for xs, _ in rows)
mixed = sum(1 for xs, _ in rows if min(xs) < 0 < max(xs))
print('mixed-sign rows', mixed)
for T in [2000, 5000, 1e4, 3e4, 1e5, 3e5, 1e6, 1e7, 1e8, 1e9, 1e10]:
    n = sum(1 for h in H if h < T)
    print(f'  N(ht<{T:.0e}) = {n}')
print('  max height', H[-1], ' median', H[len(H)//2])
# log-height histogram
bins = {}
for h in H: bins[int(log10(h))] = bins.get(int(log10(h)), 0) + 1
print('  decade histogram', dict(sorted(bins.items())))
# regular-quintuple annotation
noR5 = sum(1 for xs, ann in rows if not re.search(r'\([a-f],[a-f],[a-f],[a-f],[a-f]\)', ann))
print('  rows without a regular quintuple', noR5)
noReg = sum(1 for xs, ann in rows if not re.search(r'\([a-f],[a-f],[a-f],[a-f]', ann))
print('  rows without regular quadruple or quintuple', noReg)

# ---------- census table of rStation paper 9 (all signs, height < T) ----------
T = [10, 30, 100, 300, 500, 1000, 1500, 2000]
cnt = {
 2: [311, 5717, 117353, 1721395, 5710943, 29818997, 76597913, 150180957],
 3: [58, 1432, 36296, 534902, 1729952, 8553762, 21149734, 40063784],
 4: [0, 69, 2801, 38533, 119219, 513147, 1182930, 2089849],
 5: [0, 0, 28, 380, 1182, 4508, 9532, 15780],
 6: [0, 0, 0, 0, 2, 2, 10, 16],
}
print('\nlocal exponents d log N / d log T (all signs)')
for m, c in cnt.items():
    ex = []
    for i in range(len(T) - 1):
        if c[i] > 0 and c[i+1] > 0:
            ex.append(f'{T[i]}-{T[i+1]}:{log(c[i+1]/c[i])/log(T[i+1]/T[i]):.2f}')
    print(f'  m={m}', ' '.join(ex))
# least squares on 500..2000 for m<=5, and positive-sextuple census 1500..5000
def fit(xs, ys):
    lx = [log(x) for x in xs]; ly = [log(y) for y in ys]
    n = len(xs); mx = sum(lx)/n; my = sum(ly)/n
    b = sum((a-mx)*(c-my) for a, c in zip(lx, ly)) / sum((a-mx)**2 for a in lx)
    return b, math.exp(my - b*mx)
alpha = {}
for m in (2, 3, 4, 5):
    b, c = fit(T[4:], cnt[m][4:]); alpha[m] = b
    print(f'  fit 500-2000 m={m}: alpha={b:.3f}')
# sextuples: all-sign census 1000..2000 plus Gibbs positive census (0,3,5,14 below 1000,1500,2000,5000)
b6p, _ = fit([1500, 2000, 5000], [3, 5, 14]); print(f'  positive sextuples 1500-5000: alpha={b6p:.2f}')
b6a, _ = fit([1500, 2000], [10, 16]); print(f'  all-sign sextuples 1500-2000: alpha={b6a:.2f}')
print('\nlog10 N_m(2000), successive differences')
L = [log10(cnt[m][-1]) for m in (2, 3, 4, 5, 6)]
D1 = [L[i] - L[i+1] for i in range(4)]
D2 = [D1[i+1] - D1[i] for i in range(3)]
print('  log10 N:', [f'{x:.2f}' for x in L]); print('  drops:', [f'{x:.2f}' for x in D1]); print('  2nd diff:', [f'{x:.2f}' for x in D2])
for d2 in (min(D2), sum(D2)/3, max(D2)):
    drop7 = D1[-1] + d2
    print(f'  extrapolated drop {drop7:.2f} -> N7(2000) ~ {10**(L[-1]-drop7):.1e} (all signs)')

# ---------- near septuples: missing radicand sizes ----------
d = json.load(open(f'{ROOT}/nearfam/census.json'))
print('\nnear-septuple census:', len(d), 'sets')
tot = 0.0; tot_sqden = 0.0; nsq = 0; n20 = 0; logs = []
qh = []
for r in d:
    xs = [F(s) for s in r['entries']]
    if len(r['failures']) != 1: continue
    n20 += 1
    i, j = r['failures'][0]
    v = xs[i]*xs[j] + 1
    N, D = abs(v.numerator), v.denominator
    sqD = issq(D); nsq += sqD
    p = 1/(2*math.sqrt(N)) if N > 0 else 1.0
    tot_sqden += p if sqD else 0
    tot += p * (1/(2*math.sqrt(D)) if not sqD else 1)
    logs.append((log10(N), log10(D), sqD))
    core = [x for k, x in enumerate(xs) if k not in (i, j)]
    qh.append((max(ht(x) for x in core), max(ht(xs[i]), ht(xs[j]))))
print(f'  20/21 sets: {n20}; failing radicand has square denominator in {nsq}')
ln = sorted(l[0] for l in logs)
print(f'  log10|num(ef+1)|: min {ln[0]:.1f} median {ln[len(ln)//2]:.1f} max {ln[-1]:.1f}')
print(f'  sum over 20/21 sets of P(num square)  [den square cases only] = {tot_sqden:.2e}')
qh.sort()
print('  core-quintuple height: min %d median %d' % (qh[0][0], qh[len(qh)//2][0]))
eh = sorted(x[1] for x in qh)
print('  max(ht e, ht f): min %d median %d' % (eh[0], eh[len(eh)//2]))
