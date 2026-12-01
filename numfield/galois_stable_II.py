"""Row II (`25/46`) of regconf §6: rational points (p,q) of the invariant curve and their septuples.

At fixed rational q the three invariant equations (sum, product, cross; regconf piezas_reflection_elim)
are solved with PARI resultants: T from the sum equation (linear), then res_s(prod, cross) in p.
For each rational point (p,q,s,T): tau = sqrt(T), B,D roots of X^2 - tau*s*X + p, E+F = tau*(1-q),
E-F = (2k - T s (1-q))/(B-D), k = ((pq)^2 - 6pq - 3)/4, A = i(B), C = i(D).
Verification: regconf's exact checker (piezas_reflection_nf.decode, variant II).
Run from numfield/: ../venv/bin/python -I galois_stable_II.py QHEIGHT
"""
import json
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "regconf"))
import sympy as sy  # noqa: E402
from cypari2 import Pari  # noqa: E402

from piezas_reflection_elim import cross_eq, prod_eq, sum_eq, T, p, q, s  # noqa: E402
import piezas_reflection_nf as nf  # noqa: E402

pari = Pari()
pari.allocatemem(256 << 20, 2 << 30, silent=True)


def core(x):
    x = Fraction(x)
    return int(pari.core(x.numerator * x.denominator)) if x else 0


def P(e):
    return pari(str(sy.expand(e)).replace("**", "^"))


def main():
    H = int(sys.argv[1])
    Tn = sy.solve(sum_eq, T)[0]
    num_T, den_T = sy.fraction(sy.cancel(Tn))
    prod_num = sy.fraction(sy.cancel(prod_eq.subs(T, Tn)))[0]
    cross_num = sy.fraction(sy.cancel(cross_eq.subs(T, Tn)))[0]
    Pp, Pc, NT, DT = P(prod_num), P(cross_num), P(num_T), P(den_T)
    vq, vp, vs = pari("q"), pari("p"), pari("s")
    found = []
    qs = sorted({Fraction(a, b) for b in range(1, H + 1) for a in range(-H, H + 1) if gcd(a, b) == 1},
                key=lambda x: (max(abs(x.numerator), x.denominator), x))
    for q0 in qs:
        pq = pari(str(q0))
        f1, f2 = pari.subst(Pp, vq, pq), pari.subst(Pc, vq, pq)
        if not f1 or not f2:
            continue
        r = pari.polresultant(f1, f2, vs)
        if not r:
            continue
        for p0 in pari.nfroots(None, pari.subst(r, vp, pari("x")) if False else r):
            g = pari.gcd(pari.subst(f1, vp, p0), pari.subst(f2, vp, p0))
            if pari.poldegree(g, vs) < 1:
                continue
            for s0 in pari.nfroots(None, g):
                dT = pari.substvec(DT, [vp, vq, vs], [p0, pq, s0])
                if not dT:
                    continue
                T0 = pari.substvec(NT, [vp, vq, vs], [p0, pq, s0]) / dT
                found.append((Fraction(str(p0)), q0, Fraction(str(s0)), Fraction(str(T0))))
    print("rational (p,q,s,T) with H(q) <=", H, ":", len(found), flush=True)
    for p0, q0, s0, T0 in found:
        rec = dict(p=str(p0), q=str(q0), s=str(s0), T=str(T0))
        if T0 == 0:
            rec["status"] = "T=0"
            print(json.dumps(rec)); continue
        d1 = T0 * s0 * s0 - 4 * p0
        rec["classes"] = dict(T=core(T0), d1=core(d1), one_plus_T=core(1 + T0))
        try:
            nf.decode(pari, "II", pari(str(p0)), pari(str(q0)), pari(str(s0)), pari(str(T0)))
            rec["status"] = "ordinary: all 21 roots verified"
        except Exception as e:
            rec["status"] = "guard/degenerate: " + type(e).__name__ + " " + str(e)[:50]
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
