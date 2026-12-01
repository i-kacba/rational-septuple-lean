"""Certificates for the Klein sextuple over Q(i)(t) (degree-4 entries):
   tau = s^2, s = (t^2+1)/(2t), so tau - 1 = r^2, r = (t^2-1)/(2t).
   x0 = 3i tau, x1 = 3i/tau, x2 = i(2-tau)/3, x3 = i(2tau-1)/(3tau),
   x4 = ((4-3i)tau + 4+3i)/(3(tau-1)), x5 = (-(4+3i)tau - 4+3i)/(3(tau-1)).
For each pair find a constant c and a rational function W in t with x_i x_j + 1 = c * W^2 exactly.
Prints the pairs and writes Lean-ready strings (variable i with i^2 = -1)."""
import sympy as sp
t, T = sp.symbols('t T')
I = sp.I
s = (t**2 + 1) / (2*t); r = (t**2 - 1) / (2*t)
X = [3*I*T, 3*I/T, I*(2 - T)/3, I*(2*T - 1)/(3*T), ((4 - 3*I)*T + 4 + 3*I)/(3*(T - 1)), (-(4 + 3*I)*T - 4 + 3*I)/(3*(T - 1))]
certs = []
for a in range(6):
    for b in range(a + 1, 6):
        f = sp.factor(sp.together(1 + X[a]*X[b]), extension=I)
        n, d = sp.fraction(f)
        # square-free part supported on {T, T-1}: write f = c * T^e0 (T-1)^e1 * R^2
        c = sp.Integer(1); R = sp.Integer(1); e0 = e1 = 0
        for poly, sign in ((n, 1), (d, -1)):
            cl, fl = sp.factor_list(poly, T, extension=I)
            c = c * cl**sign
            for g, m in fl:
                g = sp.Poly(g, T)
                lc = g.LC(); gm = g.monic().as_expr()
                c = c * lc**(m*sign)
                if sp.simplify(gm - T) == 0:
                    e0 += m*sign
                elif sp.simplify(gm - (T - 1)) == 0:
                    e1 += m*sign
                else:
                    assert m % 2 == 0, (a, b, g, m)
                    R = R * gm**(sign*(m//2))
        # odd parts at T, T-1 -> s, r ; even parts go to R
        W = R * T**(e0//2) * (T - 1)**(e1//2) * (s if e0 % 2 else 1) * (r if e1 % 2 else 1)
        W = sp.simplify(W.subs(T, s**2))
        lhs = (X[a]*X[b] + 1).subs(T, s**2)
        assert sp.simplify(lhs - c*W**2) == 0, (a, b)
        certs.append((a, b, sp.nsimplify(c), sp.factor(W)))
        print(a, b, 'c =', sp.nsimplify(c), ' W =', sp.factor(W))
