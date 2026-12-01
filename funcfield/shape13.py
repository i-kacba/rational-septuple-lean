"""Test the shape of the F_13 twisted septuple at other primes (twist set {0, inf}, tau = t^2):
   constant a;  for k = 1..3 a numerator N_k = tau^2 + b_k tau + r_k^2,
   z_k = N_k / (-a (tau - r_k)^2)   (then 1 + a z_k = -(2r_k+b_k) tau/(tau-r_k)^2: odd only at 0, inf)
   y_k = N_k / (e_k tau), e_k = a(2 s_k r_k - b_k)   (then 1 + a y_k = a(tau + s_k r_k)^2/(e_k tau))
   and all remaining pairs twisted squares.  Prints septuples found (exhaustive over this shape).
usage: python3 -I shape13.py p [p ...]"""
import sys, itertools
def run(p):
    inv = lambda v: pow(v % p, p - 2, p)
    def mul(a, b):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): c[i + j] = (c[i + j] + x * y) % p
        return c
    def tw_ok(F):
        F = [v % p for v in F]
        while F and F[-1] == 0: F.pop()          # roots at infinity: allowed
        if not F: return True
        k = 0
        while F[k] == 0: k += 1
        F = F[k:]                                # roots at 0: allowed
        D = len(F) - 1
        if D % 2: return False
        if D == 0: return True
        il = inv(F[-1]); g = [v * il % p for v in F]; h = D // 2
        r = [0] * (h + 1); r[h] = 1
        for kk in range(1, h + 1):
            s = sum(r[i] * r[D - kk - i] for i in range(h - kk + 1, h) if h - kk + 1 <= D - kk - i <= h - 1)
            r[h - kk] = (g[D - kk] - s) * inv(2) % p
        return mul(r, r) == g
    def compat(x, y):
        (A1, B1), (A2, B2) = x, y
        N = [(u + v) % p for u, v in zip(mul(A1, A2), mul(B1, B2))]
        return tw_ok(mul(N, mul(B1, B2)))
    sqrt = {}
    for r in range(1, p): sqrt.setdefault(r * r % p, []).append(r)
    found = 0
    for a in range(1, p):
        ca = ([a, 0, 0], [1, 0, 0])   # constant as degree-2 form a*s^2 / s^2
        pairs = []
        for b in range(p):
            for c in sqrt:
                for r in sqrt[c]:
                    if (2 * r + b) % p == 0: continue
                    N = [c, b, 1]
                    z = (N, [(-a * r * r) % p, (2 * a * r) % p, (-a) % p])     # -a (tau - r)^2
                    for s in (1, -1):
                        e = a * (2 * s * r - b) % p
                        if e == 0: continue
                        y = (N, [0, e, 0])
                        if compat(ca, y) and compat(ca, z) and compat(y, z):
                            pairs.append((y, z))
        n = len(pairs)
        adj = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                P, Q = pairs[i], pairs[j]
                if len({(tuple(A), tuple(B)) for A, B in (P[0], P[1], Q[0], Q[1])}) < 4: continue
                if all(compat(u, v) for u in P for v in Q):
                    adj[i].add(j); adj[j].add(i)
        for i in range(n):
            for j in adj[i]:
                if j <= i: continue
                for k in adj[i] & adj[j]:
                    if k <= j: continue
                    found += 1
                    if found <= 2: print('  p', p, 'a', a, pairs[i], pairs[j], pairs[k])
    print('p', p, 'septuples of this shape:', found)
for p in map(int, sys.argv[1:]): run(p)
