"""Rational points on the fixed-ac slice component F_U(r,a)=0 through P0 (ac = 495/289).
All square roots are automatic on this component, so every rational point is a septuple
candidate: loop over r=n/m, find rational roots a, rebuild the 7-tuple, verify exactly."""
import sys, time
from math import gcd
from fractions import Fraction as Fr
from pari_closure import gp
from model import septuple_from_abcd, check, is_septuple

H = int(sys.argv[1]) if len(sys.argv) > 1 else 300
gp('F=read("slice_U_factor.gp");')
U0 = Fr(495, 289)
P = [1000003, 1000033]
t = time.time(); found = []; tested = 0
for m in range(1, H + 1):
    for n in range(-H, H + 1):
        if gcd(n, m) != 1:
            continue
        r = Fr(n, m)
        if r in (0, 1, Fr(1, 2), -1):
            continue
        g = gp(f'subst(F,r,{n}/{m})')
        if g == 0:
            continue
        tested += 1
        if any(int(gp(f'#polrootsmod({g},{p})')) == 0 for p in P):
            continue
        for a in gp(f'nfroots(,{g})'):
            a = Fr(str(a))
            if a == 0:
                continue
            V = a * a * (2 * r - 1) / (r - 1) ** 2 / U0
            try:
                A = (a, V / a, U0 / a, (r * r - 1) / a)
                for e, f, x, res in septuple_from_abcd(*A):
                    if res == 0:
                        T = list(A) + [e, f, x]
                        print('POINT r=', r, 'a=', a, 'tuple', [str(z) for z in T], 'fails', check(T),
                              'SEPTUPLE' if is_septuple(T) else '', flush=True)
                        found.append(T)
            except (ZeroDivisionError, ValueError) as ex:
                print('guard at r', r, 'a', a, ex, flush=True)
    if m % 20 == 0:
        print('m', m, 'tested', tested, 'time', round(time.time() - t), flush=True)
print('done tested', tested, 'found', len(found))
