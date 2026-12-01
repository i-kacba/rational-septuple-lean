"""Independent exact verification of a number-field septuple from a mirror orbit.

Builds the absolute field L = Q(tau, sigma) over K = Q[z]/P with tau^2 = t, sigma^2 = 1+t (only the
generators actually needed), writes the 7 entries x_i = tau*y_i in L and checks with exact PARI
arithmetic: entries nonzero and distinct, and each of the 21 radicands 1 + x_i x_j is a square in L
(nfroots of Y^2 - R over L). Usage: explicit_septuple.py rows/row_KEY.json ORBIT_DEGREE [index]
"""
import json
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import analyze as A  # noqa: E402

pari = A.pari


def main():
    rec = json.loads(Path(sys.argv[1]).read_text())
    want = int(sys.argv[2])
    idx = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    cands = [o for o in A.all_orbits(rec) if int(pari.poldegree(o[0])) == want]
    f, coords = cands[idx]
    P, coords = A.monic(f, coords, want)
    t = pari.Mod(coords["t"], P)
    # tower: K -> K(sqrt t) -> K(sqrt t, sqrt(1+t)); represent everything in an absolute field Labs(w)
    Labs, emb = P, pari.Mod(pari("z"), P)  # emb: image of z in current absolute field
    vals = {k: pari.Mod(v, P) for k, v in coords.items()}
    roots = {}
    for name, target in (("tau", lambda V: V["t"]), ("sigma", lambda V: 1 + V["t"])):
        r = target(vals)
        if A.is_square(Labs, r):
            roots[name] = pari.nfroots(Labs, pari("y^2") - pari.lift(r))[0]
            continue
        rel = pari("y^2") - pari.lift(r)
        Q, a_img, k = pari.rnfequation(Labs, rel, 1)
        Q = pari.substpol(Q, pari("y"), pari("z"))
        a_img = pari.Mod(pari.substpol(pari.lift(a_img), pari("y"), pari("z")), Q)
        # new generator w = beta + k*alpha with beta^2 = r  =>  beta = w - k*alpha
        vals = {kk: pari.Mod(pari.subst(pari.lift(v), "z", a_img), Q) for kk, v in vals.items()}
        roots = {kk: pari.Mod(pari.subst(pari.lift(v), "z", a_img), Q) for kk, v in roots.items()}
        roots[name] = pari.Mod(pari("z"), Q) - k * a_img
        Labs = Q
    tau = pari.Mod(pari.lift(roots["tau"]), Labs) if "tau" in roots else None
    T, a, b, c = (pari.Mod(pari.lift(vals[v]), Labs) for v in "tabc")
    assert tau ** 2 == T
    y = [1, a / T, (T - a) / ((1 + a) * T), b / T, (T - b) / ((1 + b) * T), c / T, (T - c) / ((1 + c) * T)]
    x = [tau * v for v in y]
    n = int(pari.poldegree(Labs))
    print("key", rec["key"], "orbit degree", want, "[L:Q] =", n)
    Lred = pari.polredbest(Labs)
    print("L defined by", Labs if n <= 12 else "(degree %d)" % n)
    print("polredbest(L):", Lred)
    nonzero = all(v != 0 for v in x)
    distinct = len({str(pari.lift(v)) for v in x}) == 7
    sq = [A.is_square(Labs, 1 + u * v) for u, v in combinations(x, 2)]
    print("nonzero", nonzero, "distinct", distinct, "radicands square in L:", sum(sq), "/ 21")
    print("Diophantine septuple over L:", nonzero and distinct and all(sq))
    print("K = Q[z]/(%s); t, a, b, c in K:" % P)
    for v in "tabc":
        print("  %s = %s" % (v, pari.lift(pari.Mod(coords[v], P))))
    print("entries x_i = tau * y_i with tau^2 = t:")
    for i in range(7):
        yi = [pari.Mod(1, P), None][0] if i == 0 else None
    Tk = pari.Mod(coords["t"], P); ak, bk, ck = (pari.Mod(coords[v], P) for v in "abc")
    yk = [pari.Mod(1, P), ak / Tk, (Tk - ak) / ((1 + ak) * Tk), bk / Tk, (Tk - bk) / ((1 + bk) * Tk), ck / Tk, (Tk - ck) / ((1 + ck) * Tk)]
    for i, v in enumerate(yk):
        print("  y%d = %s" % (i, pari.lift(v)))
    emb_n = pari.polroots(P)
    print("numeric (first complex embedding of K, tau = principal sqrt):")
    r0 = emb_n[0]
    tv = pari.sqrt(pari.subst(pari.lift(Tk), "z", r0))
    print("  ", [str(pari.subst(pari.lift(v), "z", r0) * tv)[:40] for v in yk])


if __name__ == "__main__":
    main()
