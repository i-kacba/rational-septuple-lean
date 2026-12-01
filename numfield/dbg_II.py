import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "regconf"))
import sympy as sy
from piezas_reflection_elim import cross_eq, prod_eq, sum_eq, T, p, q, s
Tn = sy.solve(sum_eq, T)[0]
pt = {q: sy.Rational(11, 5), p: sy.Integer(15)}
pr = sy.factor(sy.fraction(sy.cancel(prod_eq.subs(T, Tn).subs(pt)))[0])
cr = sy.factor(sy.fraction(sy.cancel(cross_eq.subs(T, Tn).subs(pt)))[0])
print("prod:", pr); print("cross:", cr)
g = sy.gcd(sy.fraction(sy.cancel(prod_eq.subs(T, Tn).subs(pt)))[0], sy.fraction(sy.cancel(cross_eq.subs(T, Tn).subs(pt)))[0])
print("gcd:", sy.factor(g))
for s0 in sy.roots(sy.Poly(g, s)):
    print("s", s0, "T", sy.simplify(Tn.subs(pt).subs(s, s0)))
