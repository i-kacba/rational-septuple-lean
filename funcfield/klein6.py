"""Lift the Klein-twisted Moebius sextuples (fftw p 1 3) to characteristic 0.
Ansatz read off the F_41 data (inspect_clique.py): poles of the six entries in pairs at 0, 1, inf:
  x0 = l*T, x1 = l/T, x5 = (T-2)/l, x3 = -(2T-1)/(l*T), x2 = l2 (T-z2)/(T-1), x4 = l4 (T-z4)/(T-1).
Condition (twisted, T in {0,1,inf}): every odd-order zero/pole of x_i x_j + 1 lies in {0,1,inf}.
Solve exactly, then verify all 15 pairs symbolically."""
import sympy as sp
T, l, l2, z2 = sp.symbols('T l l2 z2')
I = sp.I
def odd_part_ok(f):
    """f rational function in T with coefficients in Q(i): True iff every odd-multiplicity
    zero/pole outside {0,1} is absent (infinity is in the twist set)."""
    f = sp.factor(sp.together(f), extension=I)
    n, d = sp.fraction(f)
    for poly in (n, d):
        for g, m in sp.factor_list(poly, T, extension=I)[1]:
            if sp.Poly(g, T).degree() == 0: continue
            if m % 2 == 1 and sp.simplify(g - T) != 0 and sp.simplify(g - (T - 1)) != 0 and sp.simplify(g + (1 - T)) != 0:
                # g could be c*T or c*(T-1)
                gp = sp.Poly(g, T)
                if gp.degree() == 1:
                    root = sp.solve(g, T)[0]
                    if root in (0, 1): continue
                return False
    return True
sols = []
for lam2 in (-1, -9):
    for lam in sp.solve(l**2 - lam2, l):
        # x2 conditions with x0, x1, x3, x5: double roots of the numerators
        x0, x1, x5, x3 = lam*T, lam/T, (T-2)/lam, -(2*T-1)/(lam*T)
        x = l2*(T - z2)/(T - 1)
        eqs = []
        for y in (x0, x1, x3, x5):
            n = sp.numer(sp.together(1 + x*y))
            P = sp.Poly(sp.expand(n), T)
            eqs.append(sp.discriminant(P.as_expr(), T) if P.degree() == 2 else None)
        eqs = [sp.numer(sp.together(e)) for e in eqs if e is not None]
        G = sp.groebner(eqs, l2, z2, order='lex', extension=I)
        cand = sp.solve(list(G), [l2, z2], dict=True)
        print('lambda=', lam, 'x2 candidates:', cand)
        sols.append((lam, cand))
# assemble sextuples: choose two distinct candidates for x2, x4 and test all pairs
for lam, cand in sols:
    ents0 = [lam*T, lam/T, (T-2)/lam, -(2*T-1)/(lam*T)]
    cs = [c for c in cand if c[z2] != 1 and c[l2] != 0]
    for a in range(len(cs)):
        for b in range(a + 1, len(cs)):
            xa = cs[a][l2]*(T - cs[a][z2])/(T - 1); xb = cs[b][l2]*(T - cs[b][z2])/(T - 1)
            ents = ents0 + [xa, xb]
            ok = all(odd_part_ok(1 + ents[i]*ents[j]) for i in range(6) for j in range(i+1, 6))
            if ok:
                print('SEXTUPLE (twisted, Klein):', [sp.simplify(e) for e in ents])
