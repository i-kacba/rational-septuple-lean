"""Galois-stable septuples from rational points of the reflected-Piezas invariant curves (regconf §6).

Row I (`24/56`): invariant model F(w,s)=0 (genus 3). A rational point (w,s) with p=(2w-1)/(w-1)^2,
q=w^2-1, T=T(w,s) gives the septuple {tau, A, B, C, D, E, F}: tau=sqrt(T); B,D roots of
X^2 - tau*s*X + p; E,F roots of X^2 - tau*(1-q)*X + q; A=i(B), C=i(D) with i(x)=(tau-x)/(1+tau*x).
Its entries live in a multiquadratic field; as a SET it is defined over Q(tau) (conjugation of
sqrt(d1) swaps B<->D and A<->C, of sqrt(d2) swaps E<->F), and over Q when T is a square.
We search rational points with |numerator|,denominator <= H in w, decode with regconf's exact checker,
and report the square classes of T, d1 = T s^2 - 4p, d2 = T(1-q)^2 - 4q, 1+T.
Run from numfield/: ../venv/bin/python -I galois_stable_I.py H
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

from piezas_reflection_elim import first_quotient, w, s  # noqa: E402
import piezas_reflection_nf as nf  # noqa: E402

pari = Pari()
pari.allocatemem(256 << 20, 2 << 30, silent=True)


def core(q):
    q = Fraction(q)
    return int(pari.core(q.numerator * q.denominator)) if q else 0


def main():
    H = int(sys.argv[1])
    cache = HERE / "rowI_quotient.json"
    if cache.exists():
        d = json.loads(cache.read_text())
        Fs, t1s = d["F"], d["T"]
    else:
        F, t1, _ = first_quotient()
        Fs, t1s = str(sy.expand(F)), str(t1)
        cache.write_text(json.dumps(dict(F=Fs, T=t1s)))
    Fp = pari(Fs.replace("**", "^"))
    Tp = pari(t1s.replace("**", "^"))
    W, S = pari("w"), pari("s")
    pts = []
    for den in range(1, H + 1):
        for num in range(-H, H + 1):
            if gcd(num, den) != 1:
                continue
            w0 = pari(num) / den
            fib = pari.subst(Fp, W, w0)
            if not fib or pari.poldegree(fib, S) <= 0:
                continue
            for s0 in pari.nfroots(None, fib):
                pts.append((Fraction(num, den), Fraction(str(s0))))
    print("rational points with H(w) <=", H, ":", len(pts), flush=True)
    for w0, s0 in pts:
        rec = dict(w=str(w0), s=str(s0))
        try:
            T0 = Fraction(str(pari.substvec(Tp, [W, S], [pari(str(w0)), pari(str(s0))])))
        except Exception as e:
            rec["status"] = "T pole"
            print(json.dumps(rec), flush=True)
            continue
        p0 = (2 * w0 - 1) / (w0 - 1) ** 2
        q0 = w0 * w0 - 1
        d1 = T0 * s0 * s0 - 4 * p0
        d2 = T0 * (1 - q0) ** 2 - 4 * q0
        rec.update(T=str(T0), p=str(p0), q=str(q0),
                   classes=dict(T=core(T0), d1=core(d1), d2=core(d2), one_plus_T=core(1 + T0)))
        try:
            nf.decode(pari, "I", pari(str(p0)), pari(str(q0)), pari(str(s0)), pari(str(T0)))
            rec["status"] = "ordinary: all 21 roots verified in the multiquadratic algebra"
        except Exception as e:
            rec["status"] = "guard/degenerate: " + type(e).__name__ + " " + str(e)[:60]
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
