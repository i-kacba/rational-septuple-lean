"""Prepare input for fam7.c: reduce a one-parameter sextuple family mod p, find its forcing points
(points where some entry has an odd-order pole: every 7th element x must be 0 or infinity there),
factor them over F_p, write a data file.
usage: python3 -I fam7_prep.py FAMILY p out.txt     (FAMILY in honest/families.py)"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'honest'))
import sympy as sp
from families import FAMILIES
fam, p, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
t = sp.symbols('t')
ents = [sp.cancel(sp.together(e)) for e in FAMILIES[fam](t)]
if len(sys.argv) > 4: ents = [e for k, e in enumerate(ents) if k != int(sys.argv[4])]
lines = [f"{p}"]
forcing = set()
inf_forcing = False
for e in ents:
    n, d = sp.fraction(e)
    N = sp.Poly(n, t); Dd = sp.Poly(d, t)
    # odd-order poles: factors of the denominator with odd multiplicity (over Q), and infinity
    for f, m in sp.factor_list(Dd.as_expr(), t)[1]:
        if m % 2 == 1 and sp.Poly(f, t).degree() > 0:
            forcing.add(sp.Poly(f, t).primitive()[1].as_expr())
    if (N.degree() - Dd.degree()) % 2 == 1 and N.degree() > Dd.degree():
        inf_forcing = True
    deg = max(N.degree(), Dd.degree())
    Np = [int(c) % p for c in reversed(N.all_coeffs())]; Dp = [int(c) % p for c in reversed(Dd.all_coeffs())]
    # coefficients must be integral mod p: clear rational coefficients
    lc = sp.lcm([sp.fraction(c)[1] for c in N.all_coeffs() + Dd.all_coeffs()])
    N2 = sp.Poly(n * lc, t); D2 = sp.Poly(d * lc, t)
    Np = [int(c) % p for c in reversed(N2.all_coeffs())]; Dp = [int(c) % p for c in reversed(D2.all_coeffs())]
    Np += [0] * (deg + 1 - len(Np)); Dp += [0] * (deg + 1 - len(Dp))
    lines.append(f"E {deg} " + " ".join(map(str, Np)) + " " + " ".join(map(str, Dp)))
# factor forcing polynomials over F_p
facs = []
for f in forcing:
    for g, m in sp.factor_list(sp.Poly(f, t, modulus=p))[1]:
        gp = sp.Poly(g, t, modulus=p)
        c = [int(v) % p for v in reversed(gp.monic().all_coeffs())]
        if c not in facs: facs.append(c)
for c in facs:
    lines.append(f"F {len(c)-1} " + " ".join(map(str, c)))
if inf_forcing: lines.append("I")
open(out, 'w').write("\n".join(lines) + "\n")
print(fam, 'p', p, 'forcing (over Q):', forcing, 'inf' if inf_forcing else '', '-> F_p factors:', facs)
