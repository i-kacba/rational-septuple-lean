# Fraction of quadruples of height < T (all signs, one per sign class) that contain a pair with xy = -1.
import sys
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import combinations
T = int(sys.argv[1])
els = set()
for q in range(1, T):
    for p in range(1, T):
        if gcd(p, q) == 1: els.add(F(p, q)); els.add(F(-p, q))
def sq(n): return n >= 0 and isqrt(n)**2 == n
adj = {a: set() for a in els}
# b = (t^2-1)/a, t = u/v; enumerate by Lemma 4 of rStation paper 9 (heights < T)
for a in els:
    p, q = abs(a.numerator), a.denominator
    for v in range(1, isqrt(T*q) + 2):
        g = gcd(q, v*v)
        if v*v // g >= T: continue
        umax = isqrt(v*v + T*p*g//q + 1) + 1
        for u in range(0, umax + 1):
            if gcd(u, v) != 1 or u == v: continue
            b = (F(u, v)**2 - 1) / a
            if b != 0 and b != a and max(abs(b.numerator), b.denominator) < T:
                adj[a].add(b)
for a in els:   # symmetrize defensively
    for b in list(adj[a]): adj[b].add(a)
quads = set()
for a in els:
    na = adj[a]
    for b in na:
        if not (a < b): continue
        nab = na & adj[b]
        for c in nab:
            if not (b < c): continue
            for d in nab & adj[c]:
                if c < d: quads.add((a, b, c, d))
cls = {}
for Q in quads:
    k = min(Q, tuple(sorted(-x for x in Q))); cls[k] = Q
zp = [Q for Q in cls if any(x*y == -1 for x, y in combinations(Q, 2))]
print(f'T={T}: quadruples all signs {len(quads)}, sign classes {len(cls)}, with a zero pair {len(zp)} ({100*len(zp)/len(cls):.1f}%)')
