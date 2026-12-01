# Calibration of the "random model" for ONE extra square condition on a structural candidate.
# Population: every quadruple (resp. quintuple) Q of height < T (all signs, one per sign class, complete);
# for each sub-triple (sub-quadruple) S of Q, each regular fourth (fifth) e of S with e not in Q, e != 0,
# the single extra condition e*x+1 = square, x = Q \ S.  Compare observed hits with
# predicted sum of 1/(2 sqrt(num)) over candidates with positive value and square denominator.
import sys, math, time
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import combinations
from collections import Counter
T = int(sys.argv[1]); t0 = time.time()
def ht(x): return max(abs(x.numerator), x.denominator)
def isq_int(n): return n >= 0 and isqrt(n)**2 == n
def sqrtq(v):
    if v < 0: return None
    a, b = isqrt(v.numerator), isqrt(v.denominator)
    return F(a, b) if a*a == v.numerator and b*b == v.denominator else None
els = set()
for q in range(1, T):
    for p in range(1, T):
        if gcd(p, q) == 1: els.add(F(p, q)); els.add(F(-p, q))
adj = {a: set() for a in els}
for a in els:
    p, q = abs(a.numerator), a.denominator
    for v in range(1, isqrt(T*q) + 2):
        g = gcd(q, v*v)
        if v*v // g >= T: continue
        umax = isqrt(v*v + T*p*g//q + 1) + 1
        for u in range(0, umax + 1):
            if gcd(u, v) != 1 or u == v: continue
            b = (F(u, v)**2 - 1) / a
            if b != 0 and b != a and ht(b) < T: adj[a].add(b)
for a in els:
    for b in list(adj[a]): adj[b].add(a)
print(f'T={T} vertices {len(els)} pairs {sum(len(s) for s in adj.values())//2}  ({time.time()-t0:.0f}s)', flush=True)
def cliques(k):
    out = []
    def rec(cur, cand):
        if len(cur) == k: out.append(tuple(cur)); return
        for c in sorted(cand):
            if c > cur[-1]: rec(cur + [c], cand & adj[c])
    for a in els: rec([a], adj[a])
    return out
def classes(L):
    d = {}
    for Q in L: d[min(Q, tuple(sorted(-x for x in Q)))] = Q
    return list(d)
Q4 = classes(cliques(4)); Q5 = classes(cliques(5))
print(f'quadruples {len(Q4)} quintuples {len(Q5)} (sign classes)  ({time.time()-t0:.0f}s)', flush=True)
def fourths(a, b, c):
    r, s, t = sqrtq(a*b+1), sqrtq(a*c+1), sqrtq(b*c+1)
    base = a + b + c + 2*a*b*c
    return {base + 2*r*s*t, base - 2*r*s*t}
def fifths(a, b, c, d):
    R = [sqrtq(x*y+1) for x, y in combinations((a, b, c, d), 2)]
    pr = 1
    for z in R: pr *= z
    p4 = a*b*c*d
    if p4 == 1: return set()
    num = (a+b+c+d)*(p4+1) + 2*(a*b*c+a*b*d+a*c*d+b*c*d)
    return {(num + 2*pr)/(p4-1)**2, (num - 2*pr)/(p4-1)**2}
def run(name, tuples, k, gen):
    n = pos = sqd = hits = 0; pred = 0.0; bins = Counter(); hb = Counter()
    for Q in tuples:
        for S in combinations(Q, k):
            x = [y for y in Q if y not in S][0]
            for e in gen(*S):
                if e == 0 or e in Q: continue
                v = e*x + 1; n += 1
                if v == 0: hits += 1; continue
                if v < 0: continue
                pos += 1
                N, D = v.numerator, v.denominator
                if not isq_int(D): continue
                sqd += 1
                p = 1/(2*math.sqrt(N)); pred += p
                b = int(math.log10(N)); bins[b] += p
                if isq_int(N): hits += 1; hb[b] += 1
    print(f'{name}: candidates {n}, value>0 {pos}, square denominator {sqd}, observed hits {hits}, predicted {pred:.1f}')
    for b in sorted(set(bins) | set(hb)):
        print(f'   log10 N in [{b},{b+1}): predicted {bins[b]:7.2f}  observed {hb[b]}')
run('regular fourth + 1 extra condition (level 4->5)', Q4, 3, fourths)
run('regular fifth + 1 extra condition (level 5->6)', Q5, 4, fifths)
# near-sextuple -> sextuple analogue of near-septuple -> septuple: the two regular fifths e+, e- of one
# quadruple both satisfy 4 conditions; the closing condition is e+ e- + 1 (Piezas/DKMS when it holds).
n = sqd = hits = 0; pred = 0.0
for Q in Q4:
    es = [e for e in fifths(*Q) if e != 0 and e not in Q]
    if len(es) != 2: continue
    v = es[0]*es[1] + 1; n += 1
    if v == 0: hits += 1; continue
    if v < 0 or not isq_int(v.denominator): continue
    sqd += 1; pred += 1/(2*math.sqrt(v.numerator)); hits += isq_int(v.numerator)
print(f'two regular fifths of one quadruple (14/15 -> 15/15): pairs {n}, square den {sqd}, observed {hits}, predicted {pred:.1f}')
print(f'done {time.time()-t0:.0f}s')
