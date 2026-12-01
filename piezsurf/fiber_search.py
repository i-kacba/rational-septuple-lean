"""Search rational points of S over many Piezas parameters r (not just r0 = 21/10).

A rational point of S_r has U = ac in the image of C_M(Q) -> E_M(Q) (Z+1 square), and then a is a
rational root of the fibre norm polynomial Hn_r(U, a).  All other square roots are automatic on S
(ab+1, bd+1, cd+1), so any rational root gives a 7-tuple candidate; verify exactly.
"""
import sys, time, itertools
from math import gcd
from fractions import Fraction as Fr
from pari_closure import gp
from model import septuple_from_abcd, check, is_septuple, is_sq

H = int(sys.argv[1]) if len(sys.argv) > 1 else 12
B = int(sys.argv[2]) if len(sys.argv) > 2 else 3
PR = [1000003, 1000033]
gp("Rtest='R; Atest='A; vr='r; vU='U; va='a;")
t0 = time.time()
rs = sorted({Fr(n, m) for m in range(1, H + 1) for n in range(-H, H + 1) if gcd(n, m) == 1},
            key=lambda x: (max(abs(x.numerator), x.denominator), x))
if len(sys.argv) > 3 and sys.argv[3] != 'all':
    rs = [Fr(sys.argv[3])]
hits = []
for r in rs:
    if r in (0, 1, -1, Fr(1, 2)):
        continue
    p_ = r * r - 1; q = (2 * r - 1) / (r - 1) ** 2; M = p_ * q
    if M in (0, 1) or q == 0:
        continue
    E = gp(f'ellinit([0,1+{M},0,{M},0])')
    try:
        rk = gp.ellrank(E)
    except Exception as ex:
        print('ellrank fail', r, ex, flush=True)
        continue
    gens = list(rk[3])
    MINRANK = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    if len(gens) < MINRANK:
        continue
    tt_ = gp.elltors(E)
    T = [gp('[0]')]
    for gen_, ordr in zip(list(tt_[2]), list(tt_[1])):
        T = [gp.elladd(E, Tq, gp.ellmul(E, gen_, j)) for Tq in T for j in range(int(ordr))]
    gp(f'one=1; rr={r}; Lr=clos(rr,U,a,1); Hr=numerator(nrm(Lr[1]));')
    Us = set()
    BB = B if len(gens) <= 2 else max(2, B - 2)
    rng = range(-BB, BB + 1)
    for cs in itertools.product(rng, repeat=len(gens)):
        P = gp('[0]')
        for c, g in zip(cs, gens):
            if c:
                P = gp.elladd(E, P, gp.ellmul(E, g, c))
        for tt in T:
            Q = gp.elladd(E, P, tt)
            if Q == gp('[0]'):
                continue
            Z = Fr(str(Q[0]))
            if Z in (0, -1, -M) or not is_sq(Z + 1) or not is_sq(1 + M / Z):
                continue
            Us.add(Z)
    nU = 0
    for U in Us:
        if U in (p_, q, M / p_, M / q):
            continue  # collisions c=d, a=b etc.
        g = gp(f'subst(Hr,U,{U})')
        if g == 0:
            continue
        nU += 1
        if any(int(gp(f'#polrootsmod({g},{pp})')) == 0 for pp in PR):
            continue
        for a in gp(f'nfroots(,{g})'):
            a = Fr(str(a))
            if a == 0:
                continue
            V = a * a * q / U
            try:
                A = (a, V / a, U / a, p_ / a)
                for e, f, x, res in septuple_from_abcd(*A):
                    if res == 0:
                        Tp = list(A) + [e, f, x]
                        fl = check(Tp)
                        tag = 'SEPTUPLE' if is_septuple(Tp) else ('guard' if not fl else '')
                        print('POINT r=', r, 'U=', U, 'a=', a, [str(z) for z in Tp], 'fails', fl, tag, flush=True)
                        hits.append(Tp)
            except (ZeroDivisionError, ValueError) as ex:
                print('pole', r, U, a, ex, flush=True)
    print('r', r, 'rank', len(gens), 'U-points', nU, 'time', round(time.time() - t0), flush=True)
print('done; hits', len(hits))
