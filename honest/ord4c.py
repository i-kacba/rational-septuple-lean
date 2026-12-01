"""4-cycle 7-sets: force a diagonal by a regular quadruple / regular quintuple relation.

For each order-4 triple: T=(X,Y) generic on E', d0=X/abc, d1=x(T+S')/abc, d2=x(T+2S')/abc,
d3=x(T-S')/abc.  For a diagonal pair (di,dj) and a relation among {di,dj}+others that forces
di*dj+1 to be a square (regular quadruple {di,dj,u,v}: (di+dj-u-v)^2=4(di dj+1)(uv+1);
regular quintuple {u,v,w,di,dj}), reduce mod Y^2=f(X), take the norm polynomial in X, and
test every rational root.  PARI variables: x plays Y (main), u plays X.
Usage: ord4c.py o4/*.jsonl
"""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
from ec import pari, P, M
import ec

Yv = pari('x'); Xv = pari('u')


def r4p(a, b, c, d):
    return (a + b - c - d)**2 - 4*(a*b + 1)*(c*d + 1)


def r5p(a, b, c, d, e):
    return (a*b*c*d*e + 2*a*b*c + a + b + c - d - e)**2 - 4*(a*b+1)*(a*c+1)*(b*c+1)*(d*e+1)


seen = set()
stats = {"rel": 0, "roots": 0, "valid": 0}
for fn in sys.argv[1:]:
    for line in open(fn):
        r = json.loads(line)
        a, b, c = [mpq(v) for v in r["triple"]]
        key = frozenset(map(abs, (a, b, c)))
        if key in seen:
            continue
        seen.add(key)
        E = ec.triple_curve(a, b, c)
        abc = a * b * c
        rst = qsqrt((a*b+1)*(a*c+1)*(b*c+1))
        Sp = [P(mpq(1)), P(rst)]
        A = pari.ellmul(E, Sp, 2)
        e = M(A[0])
        ee = [-a*b, -a*c, -b*c]
        k = 1
        for e2 in ee:
            if e2 != e:
                k *= (e - e2)
        s2 = P(a*b + a*c + b*c)
        f = (Xv + P(a*b)) * (Xv + P(a*c)) * (Xv + P(b*c))
        modp = Yv**2 - f
        lam_p = (Yv - P(rst)) / (Xv - 1)
        lam_m = (Yv + P(rst)) / (Xv - 1)
        x1 = lam_p**2 - s2 - Xv - 1
        x3 = lam_m**2 - s2 - Xv - 1
        x2 = P(e) + P(k) / (Xv - P(e))
        al = P(abc)
        D = [Xv / al, x1 / al, x2 / al, x3 / al]
        base = [P(a), P(b), P(c)]
        for (i, j), others in [((0, 2), [base[0], base[1], base[2], D[1], D[3]]),
                               ((1, 3), [base[0], base[1], base[2], D[0], D[2]])]:
            di, dj = D[i], D[j]
            rels = []
            idx = list(range(5))
            for p, q in itertools.combinations(idx, 2):
                if {p, q} == {3, 4}:
                    continue
                rels.append(r4p(di, dj, others[p], others[q]))
            for p, q, s in itertools.combinations(idx, 3):
                if 3 in (p, q, s) and 4 in (p, q, s):
                    continue
                rels.append(r5p(others[p], others[q], others[s], di, dj))
            for G in rels:
                stats["rel"] += 1
                # clear denominators in Y, reduce modulo the curve
                G = pari.lift(pari.Mod(pari.numerator(pari.liftall(G)) if False else G, modp)) if False else G
                num = pari.numerator(G)        # polynomial in x (=Y) with coeffs in Q[u]
                red = pari.lift(pari.Mod(num, modp))
                c0 = pari.polcoef(red, 0, Yv); c1 = pari.polcoef(red, 1, Yv)
                N = pari.numerator(c0**2 - f * c1**2)
                if N == 0:
                    print("identically zero relation!", r["m"], flush=True)
                    continue
                for pol in pari.factor(N)[0]:
                    if pari.poldegree(pol, Xv) != 1:
                        continue
                    stats["roots"] += 1
                    X = M(-pari.polcoef(pol, 0, Xv) / pari.polcoef(pol, 1, Xv))
                    Y2 = (X + a*b) * (X + a*c) * (X + b*c)
                    if not issq(Y2) or X == 1:
                        continue
                    for Y in (qsqrt(Y2), -qsqrt(Y2)):
                        T = [P(X), P(Y)]
                        pts = [T]
                        for _ in range(3):
                            pts.append(pari.elladd(E, pts[-1], Sp))
                        if any(len(q) == 1 for q in pts):
                            continue
                        ds = [M(q[0]) / abc for q in pts]
                        S7 = [a, b, c] + ds
                        if 0 in ds or len(set(S7)) < 7:
                            continue
                        if not all(issq(a*d+1) and issq(b*d+1) and issq(c*d+1) for d in ds):
                            continue
                        stats["valid"] += 1
                        mis = missing(S7)
                        print("VALID", r["m"], fmt(S7), "missing", len(mis), flush=True)
                        if not mis:
                            print("!!!!! SEPTUPLE", fmt(S7), flush=True)
print("triples", len(seen), stats)
