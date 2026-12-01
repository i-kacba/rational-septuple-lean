"""Lift the F_17 Klein-twisted septuple (fftw 17 2 3) to characteristic 0.
Ansatz read off the F_17 data (inspect_clique.py), tau-coordinate, twist set {0,1,inf}:
  x1 = -(T+1)/(2T), x2 = (T+1)/2, x3 = -(T+1)/(4(T-1))                (forced: lambda products)
  x0 = 4 (T^2 + a0 T + 1)/(T^2-1),  (2 + 4 a0)^2 = 32                   (from pairs with x1, x2, x3)
  x4 = (49T^2 - 94T + 49)/(12 (T^2-1))                                  (from pairs with x1, x2, x3)
  x5 = m5 (T-1)(T-r5)/(T(T+1)),  x6 = m6 (T-1)(T-r6)/(T+1)             (unknown)
Solve for m5, r5, m6, r6 and check all 21 pairs exactly."""
import sympy as sp, itertools
T, m5, r5, m6, r6 = sp.symbols('T m5 r5 m6 r6')
s2 = sp.sqrt(2)
def twisted_conditions(f):
    """f = 1 + x*y as a rational function of T; return polynomial equations (in the unknowns)
    expressing: after removing all factors T and (T-1), numerator*denominator is a constant times a square.
    Implemented for numerators of degree <= 4: we return the 'square' conditions via discriminant /
    subresultant-type equations computed on the reduced polynomial."""
    n, d = sp.fraction(sp.cancel(sp.together(f)))
    P = sp.Poly(sp.expand(n * d), T)
    return P
def is_twisted_square(f):
    f = sp.factor(sp.cancel(sp.together(f)), extension=s2)
    n, d = sp.fraction(f)
    for poly in (n, d):
        for g, m in sp.factor_list(poly, T, extension=s2)[1]:
            g = sp.Poly(g, T)
            if g.degree() == 0: continue
            if m % 2 == 1:
                if g.degree() == 1:
                    root = -g.all_coeffs()[1] / g.all_coeffs()[0]
                    if sp.simplify(root) in (0, 1): continue
                return False
    return True
x1 = -(T + 1) / (2*T); x2 = (T + 1) / 2; x3 = -(T + 1) / (4*(T - 1))
x4 = (49*T**2 - 94*T + 49) / (12*(T**2 - 1))
sols_total = []
for sgn in (1, -1):
    a0 = -sp.Rational(1, 2) + sgn*s2
    x0 = 4*(T**2 + a0*T + 1) / (T**2 - 1)
    base = [x0, x1, x2, x3, x4]
    ok = all(is_twisted_square(1 + u*v) for u, v in itertools.combinations(base, 2))
    print('sign', sgn, 'base quintuple {x0..x4} twisted-Diophantine:', ok)
    # x5: conditions with x1, x2, x3 (double roots of quadratic numerators after cancellation)
    for name, X, unk in (('x5', m5*(T - 1)*(T - r5)/(T*(T + 1)), (m5, r5)), ('x6', m6*(T - 1)*(T - r6)/(T + 1), (m6, r6))):
        eqs = []
        for y in (x1, x2, x3):
            n, d = sp.fraction(sp.cancel(sp.together(1 + X*y)))
            # remove factors T, T-1 from n*d is not polynomial-friendly with unknowns; instead require
            # the numerator, divided by its T and (T-1) factors at generic unknowns, to be a perfect square:
            P = sp.Poly(sp.expand(n), T)
            # strip a factor T if constant term vanishes identically, strip (T-1) if P(1)==0 identically
            while P.degree() > 0 and sp.simplify(P.eval(0)) == 0: P = sp.Poly(sp.cancel(P.as_expr() / T), T)
            while P.degree() > 0 and sp.simplify(P.eval(1)) == 0: P = sp.Poly(sp.cancel(P.as_expr() / (T - 1)), T)
            if P.degree() == 2:
                eqs.append(sp.numer(sp.together(P.discriminant())))
            elif P.degree() == 1:
                # single root must be 0 or 1 (or the leading coefficient must vanish)
                c1, c0 = P.all_coeffs()
                eqs.append(sp.numer(sp.together(c0 * (c1 + c0))))
            elif P.degree() >= 3:
                eqs.append(None)
        eqs = [e for e in eqs if e is not None]
        sol = sp.solve(eqs, list(unk), dict=True)
        good = []
        for so in sol:
            Xs = sp.simplify(X.subs(so))
            if Xs == 0 or sp.simplify(sp.diff(Xs, T)) == 0: continue
            if all(is_twisted_square(1 + Xs*b) for b in base):
                good.append(Xs)
        print('  ', name, 'candidates compatible with x0..x4:', good)
        sols_total.append((sgn, name, good))
    # assemble
    c5 = [g for (s_, n_, g) in sols_total if s_ == sgn and n_ == 'x5'][0]
    c6 = [g for (s_, n_, g) in sols_total if s_ == sgn and n_ == 'x6'][0]
    for u in c5:
        for v in c6:
            if is_twisted_square(1 + u*v):
                print('SEPTUPLE (Klein-twisted) sign', sgn, ':', [sp.factor(e, extension=s2) for e in base + [u, v]])
