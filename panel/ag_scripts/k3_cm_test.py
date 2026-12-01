# CM-field test for the Piezas base K3 (piezsurf/REPORT.md §2.3):
#   E_M : Y^2 = Z (Z+1) (Z + M(r)),  M(r) = (r+1)(2r-1)/(r-1),  rho = 20.
# For a singular K3, #X(F_p) = 1 + p^2 + p*(NS trace) + a_p(T), so the transcendental trace
# a_p(T) is congruent (mod p, up to a small boundary correction) to S(p) = sum over fibres of
# sum_Z chi(cubic).  CM by K forces a_p(T) = 0 for p inert in K, i.e. S(p) mod p is small.
import sys
def S(p):
    sq = [0]*p
    for y in range(1, p): sq[y*y % p] = 1
    chi = [0] + [1 if sq[z] else -1 for z in range(1, p)]
    tot = 0
    for r in range(p):
        if r == 1 % p: continue
        M = (r+1)*(2*r-1) * pow(r-1, -1, p) % p
        tot += sum(chi[(z*(z+1)*(z+M)) % p] for z in range(p))
    return tot
def primes(n):
    return [q for q in range(5, n) if all(q % d for d in range(2, int(q**0.5)+1))]
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
for p in primes(N):
    s = S(p) % p
    if s > p//2: s -= p
    print(f"p={p:4d} p%4={p%4} p%8={p%8} p%3={p%3}  S(p) mod p (centered) = {s}")
