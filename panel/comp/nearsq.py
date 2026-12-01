# Near-septuples: size of the failing radicand's numerator and its square part (structural square factors?).
import json, sys, math
from fractions import Fraction as F
from math import isqrt, log10
d = json.load(open(sys.argv[1]))
def sq_part_small(n, B=10**5):
    # square part from primes < B (trial division); returns (square part m^2, cofactor)
    m2 = 1; p = 2
    while p < B and p*p <= n:
        e = 0
        while n % p == 0: n //= p; e += 1
        if e >= 2: m2 *= p**(2*(e//2))
        p += 1 if p == 2 else 2
    return m2, n
rows = []
for r in d:
    if len(r['failures']) != 1: continue
    xs = [F(s) for s in r['entries']]; i, j = r['failures'][0]
    v = xs[i]*xs[j] + 1; N, D = abs(v.numerator), v.denominator
    if isqrt(D)**2 != D: continue
    m2, rest = sq_part_small(N)
    rows.append((log10(N), log10(m2), N))
rows.sort()
print('square-denominator near-septuples:', len(rows))
print('log10 N  | log10 (square part from primes<1e5)')
for a, b, N in rows[:12]: print(f'  {a:6.1f} | {b:5.1f}')
avg = sum(b for a, b, N in rows)/len(rows)
print(f'mean log10 square part {avg:.2f}; mean log10 N {sum(a for a,b,N in rows)/len(rows):.1f}')
P = sum(1/(2*math.sqrt(N)) for a, b, N in rows)
Ps = sum(1/(2*math.sqrt(N/10**b)) for a, b, N in rows)
print(f'sum P(N square) = {P:.2e};  with known square part removed = {Ps:.2e}')
