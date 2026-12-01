"""For each one-parameter sextuple family over Q(t) (../honest/families.py): the forcing points
(points of P^1(Q-bar) where some entry has an odd-order pole).  By the pole rule (REPORT §2.1) any 7th
element x in Q-bar(t) is 0 or infinity at each of them, so deg x >= ceil(#forcing/2).  Also checks that
every entry is 0 or infinity at every forcing point (consistency of the rule on the family itself)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'honest'))
import sympy as sp
from families import FAMILIES
t = sp.symbols('t')
for name, F in FAMILIES.items():
    ents = [sp.cancel(sp.together(e)) for e in F(t)]
    forcing = {}  # irreducible factor -> degree ; 'inf'
    degs = []
    for e in ents:
        n, d = sp.fraction(e)
        N, D = sp.Poly(n, t), sp.Poly(d, t)
        degs.append(max(N.degree(), D.degree()))
        for g, m in sp.factor_list(D.as_expr(), t)[1]:
            if m % 2 == 1 and sp.Poly(g, t).degree() > 0:
                forcing[sp.Poly(g, t).monic().as_expr()] = sp.Poly(g, t).degree()
        if N.degree() > D.degree() and (N.degree() - D.degree()) % 2 == 1:
            forcing['inf'] = 1
    npts = sum(forcing.values())
    # consistency: each entry must be 0 or inf at every forcing point
    ok = True
    for g in forcing:
        if g == 'inf': continue
        for e in ents:
            n, d = sp.fraction(e)
            if sp.rem(sp.Poly(n, t), sp.Poly(g, t)).is_zero or sp.rem(sp.Poly(d, t), sp.Poly(g, t)).is_zero: continue
            ok = False
    print(f"{name:10s} entry degrees {degs}  forcing points: {npts} (factors: {len(forcing)})  => any 7th element has degree >= {(npts + 1)//2}   rule consistent on family: {ok}")
