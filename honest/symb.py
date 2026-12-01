"""Symbolic (over Q(t)) structure of candidate 7th elements for 1-parameter sextuple families.

For each family {x1..x6}(t): candidates = regular extensions of all 15 sub-quadruples and
of all 20 sub-triples.  For each candidate g and each x_i we decide whether g*x_i+1 is a
square in Q(t) (structural edge).  For the non-structural conditions we report the genus of
the curve y^2 = squarefree part of g*x_i+1.
Output: per candidate, #identical conditions and genus list of the remaining ones.
"""
import sys, itertools, json
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
sys.path.insert(0, '.')
from families import FAMILIES

t = pari('t')


def rsqrt(F):
    """sqrt of a rational function in Q(t) if it is a square, else None."""
    F = pari(F)
    n, d = pari.numerator(F), pari.denominator(F)
    # make leading coeff handling: issquare on polynomials with rational coeffs
    okn, rn = n.issquare(1) if False else (None, None)
    r1 = pari(f"my(r); if(issquare({n}, &r), r, 0)")
    r2 = pari(f"my(r); if(issquare({d}, &r), r, 0)")
    if r1 == 0 and n != 0:
        return None
    if r2 == 0:
        return None
    return r1 / r2


def sqfree_deg(F):
    """Degree of squarefree part of num*den (degree of the hyperelliptic model), and const sq test."""
    F = pari(F)
    s = pari.numerator(F) * pari.denominator(F)
    fa = pari.factor(s)
    deg = 0
    lead = pari.pollead(s)
    for p, e in zip(fa[0], fa[1]):
        if int(e) % 2 == 1:
            deg += int(pari.poldegree(p))
    return deg


def genus_from_deg(D):
    # y^2 = f(t), deg f = D squarefree: genus = ceil(D/2)-1 ; D=0 means constant (twist)
    if D <= 2:
        return 0
    return (D + 1) // 2 - 1


def analyze(name, fam):
    X = fam(t)
    labels = "abcdef"
    sq = {}
    for i, j in itertools.combinations(range(6), 2):
        r = rsqrt(X[i] * X[j] + 1)
        assert r is not None, (name, i, j)
        sq[(i, j)] = sq[(j, i)] = r
    cands = []
    for Q4 in itertools.combinations(range(6), 4):
        a, b, c, d = [X[i] for i in Q4]
        p = a * b * c * d
        if p == 1:
            continue
        R = 1
        for i, j in itertools.combinations(Q4, 2):
            R *= sq[(i, j)]
        s1 = a + b + c + d
        s3 = a * b * c + a * b * d + a * c * d + b * c * d
        for sgn in (1, -1):
            g = (s1 * (p + 1) + 2 * s3 + sgn * 2 * R) / (p - 1) ** 2
            cands.append(("Q" + "".join(labels[i] for i in Q4) + ("+" if sgn > 0 else "-"), g))
    for T3 in itertools.combinations(range(6), 3):
        a, b, c = [X[i] for i in T3]
        R = sq[(T3[0], T3[1])] * sq[(T3[0], T3[2])] * sq[(T3[1], T3[2])]
        for sgn in (1, -1):
            g = a + b + c + 2 * a * b * c + sgn * 2 * R
            cands.append(("T" + "".join(labels[i] for i in T3) + ("+" if sgn > 0 else "-"), g))
    res = []
    for lab, g in cands:
        if g == 0:
            res.append((lab, "zero"))
            continue
        same = [labels[i] for i in range(6) if g == X[i]]
        if same:
            res.append((lab, "equals " + same[0]))
            continue
        ident = []
        rest = []
        for i in range(6):
            F = g * X[i] + 1
            if F == 0:
                ident.append(labels[i] + "(0)")
                continue
            if rsqrt(F) is not None:
                ident.append(labels[i])
            else:
                D = sqfree_deg(F)
                rest.append((labels[i], D, genus_from_deg(D)))
        res.append((lab, ident, rest))
    return res


if __name__ == "__main__":
    names = sys.argv[1:] or list(FAMILIES)
    for name in names:
        res = analyze(name, FAMILIES[name])
        print("=== family", name, flush=True)
        for r in res:
            if len(r) == 2:
                print("  ", r[0], r[1])
            else:
                lab, ident, rest = r
                print("  ", lab, "ident=%d" % len(ident), ident, "rest(label,deg,genus)=", rest, flush=True)
