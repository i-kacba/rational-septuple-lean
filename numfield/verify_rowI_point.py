"""Exact, self-contained verification of the Row I Galois-stable septuple at (w,s) = (-3/5, 737/400).

No regconf imports: entries are built from tau^2 = T, B,D roots of X^2 - tau*s*X + p, E,F roots of
X^2 - tau*(1-q)*X + q, A = i(B), C = i(D), i(x) = (tau-x)/(1+tau*x); then the smallest field L over
which all 21 radicands 1 + x_i x_j are squares is built by adjoining square roots one at a time
(absolute fields via rnfequation), and every check is exact (nfroots over L).
"""
import sys
from fractions import Fraction
from itertools import combinations

import cypari2

pari = cypari2.Pari()
pari.allocatemem(256 << 20, 2 << 30, silent=True)
pari("[t,a,b,c]"); pari("z")

w0 = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(-3, 5)
s0 = Fraction(sys.argv[2]) if len(sys.argv) > 2 else Fraction(737, 400)
T0 = Fraction(sys.argv[3]) if len(sys.argv) > 3 else Fraction(-100, 99)
p0 = (2 * w0 - 1) / (w0 - 1) ** 2
q0 = w0 * w0 - 1
P = lambda q: pari(str(q))


class Field:
    """Absolute number field Q[z]/(pol) with a list of tracked elements (polmods)."""

    def __init__(self):
        self.pol = pari("z - 1")  # Q
        self.items = {}

    def elt(self, q):
        return pari.Mod(P(q), self.pol)

    def is_square(self, r):
        return r == 0 or len(pari.nfroots(self.pol, pari("y^2") - pari.lift(r))) > 0

    def sqrt(self, r):
        """Return a square root of r, extending the field if needed."""
        if self.is_square(r):
            return pari.nfroots(self.pol, pari("y^2") - pari.lift(r))[0]
        Q, a_img, k = pari.rnfequation(self.pol, pari("y^2") - pari.lift(r), 1)
        Q = pari.substpol(Q, pari("y"), pari("z"))
        a_img = pari.Mod(pari.substpol(pari.lift(a_img), pari("y"), pari("z")), Q)
        beta = pari.Mod(pari("z"), Q) - k * a_img
        Qr, conv = pari.polredbest(Q, 1)
        self._move(Q, a_img, None)
        beta = pari.Mod(pari.lift(beta), Q)
        self._move(Qr, None, conv)
        return pari.Mod(pari.subst(pari.lift(beta), "z", conv), Qr)

    def _move(self, Q, a_img, conv):
        new = {}
        for k, v in self.items.items():
            lv = pari.lift(v)
            if a_img is not None and pari.poldegree(self.pol) > 1:
                lv = pari.lift(pari.subst(lv, "z", a_img))
            if conv is not None:
                lv = pari.lift(pari.subst(lv, "z", conv))
            new[k] = pari.Mod(lv, Q)
        self.items = new
        self.pol = Q


L = Field()
tau = L.sqrt(L.elt(T0)); L.items["tau"] = tau
d1 = L.items["tau"] ** 2 * P(s0) ** 2 - 4 * P(p0)
r1 = L.sqrt(d1); L.items["r1"] = r1
tau = L.items["tau"]
B = (tau * P(s0) + L.items["r1"]) / 2
D = (tau * P(s0) - L.items["r1"]) / 2
L.items.update(B=B, D=D)
d2 = tau ** 2 * P(1 - q0) ** 2 - 4 * P(q0)
r2 = L.sqrt(d2); L.items["r2"] = r2
tau, B, D = (L.items[k] for k in ("tau", "B", "D"))
E = (tau * P(1 - q0) + L.items["r2"]) / 2
F = (tau * P(1 - q0) - L.items["r2"]) / 2
iota = lambda x: (tau - x) / (1 + tau * x)
A, C = iota(B), iota(D)
x = [tau, A, B, C, D, E, F]
names = ["tau", "A", "B", "C", "D", "E", "F"]
for k, v in zip(names, x):
    L.items[k] = v
print("w, s, T, p, q =", w0, s0, T0, p0, q0)
print("field of the entries: degree", int(pari.poldegree(L.pol)), "poly", L.pol)
# adjoin square roots of radicands until all are squares
for i, j in combinations(range(7), 2):
    xs = [L.items[k] for k in names]
    R = 1 + xs[i] * xs[j]
    if not L.is_square(R):
        L.items[f"R{i}{j}"] = L.sqrt(R)
xs = [L.items[k] for k in names]
n = int(pari.poldegree(L.pol))
print("septuple field L: degree", n, "poly", L.pol)
print("nfdisc factor:", pari.factor(pari.nfdisc(L.pol)) if n <= 16 else "skipped")
print("subfields of L (degree 2):", [str(pari.polredabs(sf[0])) for sf in pari.nfsubfields(L.pol, 2)])
ok_nonzero = all(v != 0 for v in xs)
ok_distinct = len({str(pari.lift(v)) for v in xs}) == 7
ok_sq = [L.is_square(1 + xs[i] * xs[j]) for i, j in combinations(range(7), 2)]
print("nonzero", ok_nonzero, "distinct", ok_distinct, "squares", sum(ok_sq), "/ 21")
print("DIOPHANTINE SEPTUPLE OVER L:", ok_nonzero and ok_distinct and all(ok_sq))
# Galois structure: minimal polynomials of the entries over Q and the product polynomial
X = pari("x")
prod = pari(1)
for k, v in zip(names, xs):
    mp = pari.minpoly(v, "x")
    print(" ", k, "minpoly over Q:", mp)
e = [pari.minpoly(sum(v ** m for v in xs), "x") for m in (1, 2, 3)]
print("power sums p1,p2,p3 of the 7 entries: minpoly degrees", [int(pari.poldegree(m)) for m in e])
e2 = [pari.minpoly(sum(v ** (2 * m) for v in xs), "x") for m in (1, 2, 3)]
print("power sums of squares p2,p4,p6: minpolys", e2)
