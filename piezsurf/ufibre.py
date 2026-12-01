"""u-fibre search for first-stage edges (1+ab, 1-ab squares).

For fixed u, put x = v^2.  C1/C2 = (1+u^2 x)/(u^2+x) = rho^2, and C2 <=> 2(1+rho^2) square, so
rho = (k^2-4k+2)/(k^2-2) and x = (1-rho^2 u^2)/(rho^2-u^2).  The edge condition is x = v^2, i.e.
   w^2 = f_u(k) = prod of the four quadratics (q(k^2-2) -+ p(k^2-4k+2)), (q(k^2-4k+2) -+ p(k^2-2)),
a genus-3 hyperelliptic curve.  hyperellratpoints finds all k of height <= h, giving edges where u has
small height and v is unrestricted (complementary to the (u,v) box sieve).
Usage: ufibre.py Umax h nproc tid out
"""
import sys, time
from math import gcd
from fractions import Fraction as F
import cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9)

Umax, h, NP, TID, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
Umin = int(sys.argv[6]) if len(sys.argv) > 6 else 1
fo = open(out, 'w')
us = [(p, q) for q in range(max(2, Umin + 1), Umax + 1) for p in range(1, q) if gcd(p, q) == 1]
t0 = time.time(); found = 0
for idx, (p, q) in enumerate(us):
    if idx % NP != TID:
        continue
    f = pari(f'my(A=k^2-2,B=k^2-4*k+2); (({q})*A-({p})*B)*(({q})*A+({p})*B)*(({q})*B-({p})*A)*(({q})*B+({p})*A)')
    pts = pari.hyperellratpoints(f, h)
    u = F(p, q)
    seen = set()
    for P in pts:
        if len(P) < 2:
            continue
        kk = F(str(P[0]))
        A = kk * kk - 2
        if A == 0:
            continue
        rho = (kk * kk - 4 * kk + 2) / A
        den = rho * rho - u * u
        if den == 0:
            continue
        x = (1 - rho * rho * u * u) / den
        if x <= 0:
            continue
        from math import isqrt
        nx, dx = x.numerator, x.denominator
        if isqrt(nx) ** 2 != nx or isqrt(dx) ** 2 != dx:
            continue
        v = F(isqrt(nx), isqrt(dx))
        if v > 1:
            v = 1 / v
        if v in (0, 1) or v == u or v in seen:
            continue
        seen.add(v)
        a, b = sorted([u, v])
        fo.write(f'{a.numerator} {a.denominator} {b.numerator} {b.denominator}\n'); fo.flush()
        found += 1
    if idx % (NP * 500) == TID:
        print(f'u {p}/{q} idx {idx}/{len(us)} found {found} t={time.time()-t0:.0f}s', flush=True)
print('DONE', Umax, h, 'found', found, 't', round(time.time() - t0), flush=True)
