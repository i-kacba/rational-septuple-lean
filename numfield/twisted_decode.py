"""Decode regconf §8 plane points rejected only for a nonsquare scale A.

Their lift is x_i = sqrt(A) * y_i with y_i rational: test whether this is an ordinary Diophantine
septuple over Q(sqrt A) (7 distinct nonzero entries, every radicand 1 + A y_i y_j in Q^2 or A*Q^2).
Usage (from regconf/): ../venv/bin/python -I ../numfield/twisted_decode.py MODEL FIRST SECOND
"""
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
from cypari2 import Pari  # noqa: E402
import double_piezas_sieve as ds  # noqa: E402
import superpositions_h27_closures as h27  # noqa: E402

par = Pari()
model, first, second = sys.argv[1], Fraction(sys.argv[2]), Fraction(sys.argv[3])
curve = next(c for c in ds.CURVES if c.name == model)
t, w, a, f, a2, decode, core, pair, extra = ds.load(par, curve)
tt, ww = par(str(first)), par(str(second))
D, N = (h.subst(t, tt) for h in (a2.denominator(), a2.numerator()))
roots = h27.recover_a2(par, N, D, tt, ww, w, a, extra, decode, core)


def sqclass(q):
    q = Fraction(q)
    return int(par.core(q.numerator * q.denominator)) if q else 0


for root in roots:
    A = h27.as_fraction(root)
    y = [Fraction(str(v)) if not isinstance(v, Fraction) else v for v in decode(first, second, A)]
    print("A =", A, "core", sqclass(A))
    print("y =", [str(v) for v in y])
    ok = all(y) and len(set(y)) == 7
    rad = {(i, j): 1 + A * y[i] * y[j] for i, j in combinations(range(7), 2)}
    classes = {k: sqclass(v) for k, v in rad.items()}
    print("distinct nonzero:", ok)
    print("radicand square classes:", sorted(set(classes.values())))
    good = all(c in (0, 1, sqclass(A)) for c in classes.values())
    print("SEPTUPLE over Q(sqrt(%d)):" % sqclass(A), ok and good)
