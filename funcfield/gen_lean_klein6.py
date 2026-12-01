"""Generate funcfield/KleinSextuple.lean: polynomial certificates that the Klein sextuple
x_a(t) = N_a/D_a (entries of degree 4 over Q(i)) satisfies  x_a x_b + 1 = (kappa_ab * U_ab/V_ab)^2
with kappa_ab in Q(i, sqrt 2), i.e. the polynomial identity
    (N_a N_b + D_a D_b) * V^2 = kappa^2 * U^2 * D_a * D_b
in any commutative ring with elements i, w satisfying i^2 = -1, w^2 = 2.
Proof terms: linear_combination with quotients computed here (exact division by the ideal)."""
import sympy as sp
t, T, i, w = sp.symbols('t T i w')
I = sp.I
s = (t**2 + 1) / (2*t)
Xc = [3*I*T, 3*I/T, I*(2 - T)/3, I*(2*T - 1)/(3*T), ((4 - 3*I)*T + 4 + 3*I)/(3*(T - 1)), (-(4 + 3*I)*T - 4 + 3*I)/(3*(T - 1))]
kap = {(0,1): 2*I*sp.sqrt(2), (0,2): 1, (0,3): I*sp.sqrt(2), (0,4): 2 + I, (0,5): 2 - I, (1,2): sp.sqrt(2), (1,3): 1,
       (1,4): 1, (1,5): 1, (2,3): sp.sqrt(2)/3, (2,4): (1 - 2*I)/3, (2,5): (1 + 2*I)/3, (3,4): (4 + I)/3,
       (3,5): (4 - I)/3, (4,5): 4*I/3}
def to_iw(e):
    """replace sympy I, sqrt(2) by symbols i, w"""
    return sp.expand(e).subs(sp.sqrt(2), w).subs(I, i)
ents = []
for X in Xc:
    f = sp.together(X.subs(T, s**2))
    n, d = sp.fraction(sp.factor(f, extension=I))
    ents.append((sp.expand(n), sp.expand(d)))
lines = ["import Mathlib", "",
 "/-!",
 "Klein sextuple over Q(i)(t) (funcfield/REPORT.md): with s = (t^2+1)/(2t), tau = s^2 the entries",
 "  x0 = 3i tau, x1 = 3i/tau, x2 = i(2-tau)/3, x3 = i(2tau-1)/(3tau),",
 "  x4 = ((4-3i)tau+4+3i)/(3(tau-1)), x5 = (-(4+3i)tau-4+3i)/(3(tau-1))",
 "are rational functions of degree 4 in t, and every x_a x_b + 1 is the square of an explicit rational",
 "function over Q(i, sqrt 2).  Each theorem below is the cleared-denominator identity",
 "  (N_a N_b + D_a D_b) * V^2 = (kappa * U)^2 * D_a * D_b,   x_a = N_a/D_a,  x_a x_b + 1 = (kappa U/V)^2,",
 "valid in every field of characteristic 0 containing i, w with i^2 = -1, w^2 = 2.",
 "-/", "", "namespace FuncField.KleinSextuple", ""]
G = sp.groebner([i**2 + 1, w**2 - 2], i, w, t, order='lex')
for (a, b), k in kap.items():
    Na, Da = ents[a]; Nb, Db = ents[b]
    val = sp.factor(sp.together(Na*Nb/(Da*Db) + 1), extension=I)
    W2 = sp.together(val / k**2)
    n, d = sp.fraction(sp.factor(W2, extension=I))
    # n/d must be a square: take square roots of numerator and denominator
    def sqrt_poly(pexpr):
        cl, fl = sp.factor_list(pexpr, t, extension=I)
        r = sp.sqrt(cl)
        out = r
        for g, m in fl:
            assert m % 2 == 0, (a, b, g, m)
            out *= g**(m//2)
        return sp.expand(out)
    U = sqrt_poly(n); V = sqrt_poly(d)
    assert sp.simplify(U**2/V**2 * k**2 - val) == 0
    def den_lcm(e):
        e = sp.expand(e)
        dens = [sp.fraction(sp.nsimplify(c))[1] for c in sp.Poly(e, t).coeffs()]
        out = 1
        for c in dens:
            # c may be Gaussian: take denominators of real and imaginary parts
            out = sp.ilcm(out, sp.fraction(sp.re(c))[1] if c.is_number else 1)
        cs = []
        for c in sp.Poly(e, t).coeffs():
            cs += [sp.re(c), sp.im(c)]
        for c in cs:
            out = sp.ilcm(out, sp.fraction(sp.nsimplify(c))[1])
        return out
    mU, mV = den_lcm(U), den_lcm(V)
    U2, V2 = sp.expand(U * mU), sp.expand(V * mV)
    kk = sp.nsimplify(sp.simplify(k * mV / mU))   # kappa' with x_a x_b + 1 = (kappa' U2/V2)^2
    # write kappa' = kn/kd with kn in Z[i, sqrt2], kd in Z
    kr = sp.expand(kk)
    parts = [sp.re(kr.subs(sp.sqrt(2), 0)), sp.im(kr.subs(sp.sqrt(2), 0)), sp.re(sp.expand((kr - kr.subs(sp.sqrt(2), 0)) / sp.sqrt(2))), sp.im(sp.expand((kr - kr.subs(sp.sqrt(2), 0)) / sp.sqrt(2)))]
    kd = 1
    for c in parts: kd = sp.ilcm(kd, sp.fraction(sp.nsimplify(c))[1])
    kn = sp.expand(kk * kd)
    mN = {}
    for (NN, DD) in ((Na, Da), (Nb, Db)):
        m = sp.ilcm(den_lcm(NN), den_lcm(DD)); mN[(NN, DD)] = m
    Na2, Da2 = sp.expand(Na * mN[(Na, Da)]), sp.expand(Da * mN[(Na, Da)])
    Nb2, Db2 = sp.expand(Nb * mN[(Nb, Db)]), sp.expand(Db * mN[(Nb, Db)])
    Ui, Vi = to_iw(U2), to_iw(sp.expand(kd * V2))
    ki = to_iw(kn)
    Nai, Dai, Nbi, Dbi = map(to_iw, (Na2, Da2, Nb2, Db2))
    lhs = sp.expand((Nai*Nbi + Dai*Dbi) * Vi**2)
    rhs = sp.expand((ki*Ui)**2 * Dai * Dbi)
    q, rem = sp.reduced(sp.expand(lhs - rhs), [i**2 + 1, w**2 - 2], i, w, t, order='lex')
    assert rem == 0, (a, b, rem)
    def lean(e):
        e = sp.expand(e)
        s_ = sp.sstr(e).replace('**', '^')
        return s_
    lines.append(f"theorem pair_{a}{b} {{R : Type*}} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :")
    lines.append(f"    (({lean(Nai)}) * ({lean(Nbi)}) + ({lean(Dai)}) * ({lean(Dbi)})) * ({lean(Vi)}) ^ 2 =")
    lines.append(f"      (({lean(ki)}) * ({lean(Ui)})) ^ 2 * ({lean(Dai)}) * ({lean(Dbi)}) := by")
    lines.append(f"  linear_combination ({lean(q[0])}) * hi + ({lean(q[1])}) * hw")
    lines.append("")
lines.append("end FuncField.KleinSextuple")
open('KleinSextuple.lean', 'w').write("\n".join(lines) + "\n")
print('written', len(kap), 'identities')
