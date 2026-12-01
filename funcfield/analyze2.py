"""Classify the degree<=2 quintuples over F_p(t) printed by ffs2 (CLIQUE lines).
For each clique: entry degrees, constants, and whether all entries are invariant under one
involution of P^1 (i.e. pulled back from a twisted tuple over k(tau), tau a degree-2 function).
usage: python3 analyze2.py p file"""
import sys, re, itertools
from collections import Counter
p = int(sys.argv[1])
def inv(a): return pow(a % p, p - 2, p)
def parse(s):
    a, b = s.split(')/(')
    A = [int(v) for v in a.strip('(').split(',')]
    B = [int(v) for v in b.strip(')').split(',')]
    return (A, B)
def ev(c, t):  # t in F_p or 'inf'
    if t == 'inf': return c[-1] % p
    v = 0
    for x in reversed(c): v = (v * t + x) % p
    return v
def val(f, t):  # value of function on P^1(F_p) as element of F_p or 'inf'
    A, B = f
    a, b = ev(A, t), ev(B, t)
    if b == 0:
        return 'inf' if a else None  # None: indeterminate (shouldn't happen, coprime)
    return a * inv(b) % p
PTS = list(range(p)) + ['inf']
def mob_apply(M, t):
    a, b, c, d = M
    if t == 'inf':
        return 'inf' if c == 0 else a * inv(c) % p
    num, den = (a * t + b) % p, (c * t + d) % p
    return 'inf' if den == 0 else num * inv(den) % p
# all involutions in PGL2(F_p): trace 0 matrices (a,b,c,-a) with det != 0
INVOL = []
for a in range(p):
    for b in range(p):
        for c in range(p):
            if (-a * a - b * c) % p == 0: continue
            M = (a, b, c, (-a) % p)
            # normalise
            k = next(x for x in M if x)
            ik = inv(k)
            Mn = tuple(x * ik % p for x in M)
            INVOL.append(Mn)
INVOL = sorted(set(INVOL))
def invariant(f, M):
    return all(val(f, t) == val(f, mob_apply(M, t)) for t in PTS)
shapes = Counter(); examples = {}
for line in open(sys.argv[2]):
    if not line.startswith('CLIQUE'): continue
    body = line.split(':', 1)[1].replace('x1=', '').split()
    fs = [parse(s) for s in body]
    degs = tuple(sorted(len(A) - 1 for A, B in fs))
    sym = [M for M in INVOL if all(invariant(f, M) for f in fs)]
    key = (degs, len(sym) > 0)
    shapes[key] += 1
    examples.setdefault(key, line.strip())
for k, v in sorted(shapes.items()):
    print(k, v)
    print('   e.g.', examples[k][:220])
