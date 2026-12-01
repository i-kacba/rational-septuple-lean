"""Check over F_p: Diophantine tuples over F_p(t) with all entries of degree <= 1 (Moebius or constant),
at least one nonconstant.  Every degree-1 map is PGL_2-equivalent to t, so fix x1 = t and find the
largest clique among neighbours of degree <= 1.  Expected (written proof in REPORT.md): max size 3.
usage: python3 -I deg1check.py p"""
import sys, itertools
p = int(sys.argv[1])
def is_csq(f):  # f: coefficient list of a binary form of even degree n=len(f)-1 (index = power of t)
    n = len(f) - 1
    D = max((i for i, c in enumerate(f) if c % p), default=-1)
    if D < 0: return True  # zero
    if (n - D) % 2 or D % 2: return False
    lc = f[D]; il = pow(lc, p - 2, p); g = [c * il % p for c in f[:D + 1]]
    h = D // 2; r = [0] * (h + 1); r[h] = 1
    for k in range(1, h + 1):
        s = sum(r[i] * r[D - k - i] for i in range(h - k + 1, h) if h - k + 1 <= D - k - i <= h - 1)
        r[h - k] = (g[D - k] - s) * pow(2, p - 2, p) % p
    sq = [0] * (D + 1)
    for i in range(h + 1):
        for j in range(h + 1): sq[i + j] = (sq[i + j] + r[i] * r[j]) % p
    return sq == g
def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i + j] = (c[i + j] + x * y) % p
    return c
def compat(x, y):
    (A1, B1), (A2, B2) = x, y
    N = [(u + v) % p for u, v in zip(mul(A1, A2), mul(B1, B2))]
    return is_csq(mul(N, mul(B1, B2)))
fns = []
for a in range(1, p): fns.append(([a], [1]))
for a0, a1, b0, b1 in itertools.product(range(p), repeat=4):
    if (a0 * b1 - a1 * b0) % p == 0: continue
    lead = a1 if a1 else a0
    if lead != 1: continue
    fns.append(([a0, a1], [b0, b1]))
x1 = ([0, 1], [1, 0])  # t
# constants as forms of degree 0 need degree matching: treat constant c as ([c],[1]) and pad products
def pad(x, e):
    A, B = x
    return (A + [0] * (e + 1 - len(A)), B + [0] * (e + 1 - len(B))) if len(A) - 1 < e else x
def compat2(x, y):
    # make degrees consistent: a constant entry is a form of degree 0, fine with mul
    return compat(x, y)
nb = [f for f in fns if f != x1 and compat2(x1, f)]
adj = {i: set() for i in range(len(nb))}
for i, j in itertools.combinations(range(len(nb)), 2):
    if compat2(nb[i], nb[j]): adj[i].add(j); adj[j].add(i)
best = 1; ex = None
def bk(R, Pset, X):
    global best, ex
    if not Pset and not X:
        if len(R) + 1 > best: best = len(R) + 1; ex = R
        return
    for v in list(Pset):
        bk(R + [v], Pset & adj[v], X & adj[v]); Pset = Pset - {v}; X = X | {v}
bk([], set(adj), set())
print('p', p, 'neighbours of t (deg<=1):', len(nb), ' max tuple size containing t:', best, ' example:', [x1] + [nb[i] for i in (ex or [])])
