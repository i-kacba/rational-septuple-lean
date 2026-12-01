"""Galois action on the 7 entries of each ordinary orbit of a zero-dimensional mirror system.

For an orbit K = Q[z]/P with tau^2 = t, all labelled conjugates of the septuple S are the 2n tuples
(sign * sqrt(t(r)) * y(r)), r over the roots of P, both signs (if t is a square in K the conjugates of S
alone are the n tuples with tau = the K-element sqrt(t) evaluated at r; the other n are -S).
We report: [Q(set S):Q] = number of distinct 7-SETS among the conjugates of S, and the label permutations
pi with sigma(S) = (S_pi(0),...,S_pi(6)) for conjugates that coincide with S as a set (the stabilizer
image), plus conjugates equal to -S as a set.
Run from numfield/: ../venv/bin/python -I galois_perm.py rows/row_KEY.json
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import analyze as A  # noqa: E402

pari = A.pari


def conjugates(P, coords, t_square):
    zr = pari.polroots(P, precision=900)  # bits; cypari2 ignores the GP default here
    out = []
    if t_square:
        # tau as an element of K: a root of y^2 - t over K
        t = pari.Mod(coords["t"], P)
        tau = pari.lift(A.pari.nfroots(P, pari("y^2") - pari.lift(t))[0])
        signs = [(1, tau)]
    else:
        signs = [(1, None), (-1, None)]
    for r in zr:
        t, a, b, c = (pari.subst(coords[v], "z", r) for v in "tabc")
        y = [1, a / t, (t - a) / ((1 + a) * t), b / t, (t - b) / ((1 + b) * t), c / t, (t - c) / ((1 + c) * t)]
        for s, tau in signs:
            tv = pari.subst(tau, "z", r) if tau is not None else s * pari.sqrt(t)
            out.append([tv * v for v in y])
    return out


def close(v, w):
    return pari.abs(v - w) < pari("1e-30") * (1 + pari.abs(w))


def perm(S, T):
    """pi with T[i] == S[pi[i]] if T is a relabelling of S, else None."""
    pi = []
    for v in T:
        j = [k for k, w in enumerate(S) if close(v, w)]
        if len(j) != 1:
            return None
        pi.append(j[0])
    return pi if len(set(pi)) == 7 else None


def main():
    pari.set_real_precision(250)
    path = Path(sys.argv[1])
    rec = json.loads(path.read_text())
    orbits = A.all_orbits(rec)
    res = []
    for f, coords in orbits:
        n = int(pari.poldegree(f))
        P, coords = A.monic(f, coords, n)
        M = lambda g: pari.Mod(g, P)
        t, a, b, c = (M(coords[v]) for v in "tabc")
        try:
            y = [M(1), a / t, (t - a) / ((1 + a) * t), b / t, (t - b) / ((1 + b) * t), c / t, (t - c) / ((1 + c) * t)]
        except Exception:
            continue
        if any(v == 0 for v in y) or len({str(v) for v in y}) < 7:
            continue
        tsq = A.is_square(P, t)
        C = conjugates(P, coords, tsq)
        S0 = C[0]
        reps = []
        for s_ in C:
            if not any(perm(r, s_) is not None for r in reps):
                reps.append(s_)
        nsets = len(reps)
        stab = sorted({tuple(p) for s in C if (p := perm(S0, s)) is not None})
        neg = sorted({tuple(p) for s in C if (p := perm([-v for v in S0], s)) is not None})
        real = sum(1 for s_ in C if all(pari.abs(pari.imag(v)) < pari("1e-30") for v in s_))
        prec = min(int(pari.precision(v)) for s_ in C for v in s_ if v != 0)
        r = dict(degree=n, t_square=tsq, set_field_degree=nsets, min_digits=prec,
                 set_count_consistent=(len(C) // (len(stab) or 1) == nsets), stabilizer_perms=[list(p) for p in stab],
                 minus_S_perms=[list(p) for p in neg], real_conjugates=real, conjugates=len(C))
        res.append(r)
        print(json.dumps(r), flush=True)
    path.with_name(path.stem + "_perm.json").write_text(json.dumps(dict(key=rec["key"], orbits=res), indent=1))


if __name__ == "__main__":
    main()
