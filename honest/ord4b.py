"""4-cycle 7-sets: force one diagonal by a regular-quadruple relation and solve for X.

For triple {a,b,c} with 2S'=A=(e,0) (e in {-ab,-ac,-bc}), T=(X,Y) in P'+2E':
 d0 = X/abc, d2 = x(T+A)/abc with x(T+A) = e + k/(X-e), k = prod_{e'!=e}(e-e').
Relation {d0,d2,u,v} regular, u,v in {a,b,c}:  (d0+d2-u-v)^2 = 4(d0 d2+1)(uv+1)
makes d0 d2+1 a square.  We find rational roots X of the numerator, keep those that give a
point of E'(Q) in the extension coset, and test the full 7-set.
Usage: ord4b.py o4/*.jsonl
"""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
from ec import pari, P, M
import ec

x = pari('x')
tested = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        r = json.loads(line)
        a, b, c = [mpq(v) for v in r["triple"]]
        E = ec.triple_curve(a, b, c)
        abc = a * b * c
        rst = qsqrt((a*b+1)*(a*c+1)*(b*c+1))
        Sp = [P(mpq(1)), P(rst)]
        A = pari.ellmul(E, Sp, 2)
        e = M(A[0])
        roots_e = [-a*b, -a*c, -b*c]
        k = 1
        for e2 in roots_e:
            if e2 != e:
                k *= (e - e2)
        d0 = x / P(abc)
        d2 = (P(e) + P(k) / (x - P(e))) / P(abc)
        for u, v in [(a, b), (a, c), (b, c)]:
            G = (d0 + d2 - P(u) - P(v))**2 - 4*(d0*d2 + 1)*(P(u*v) + 1)
            num = pari.numerator(G)
            for root in pari.nfroots(pari("1"), num) if False else pari.polrootsreal(num) if False else []:
                pass
            fa = pari.factor(num)
            for pol in fa[0]:
                if pari.poldegree(pol) != 1:
                    continue
                X = M(-pari.polcoef(pol, 0) / pari.polcoef(pol, 1))
                tested += 1
                Y2 = (X + a*b) * (X + a*c) * (X + b*c)
                if not issq(Y2):
                    continue
                Y = qsqrt(Y2)
                T = [P(X), P(Y)]
                pts = [T]
                for _ in range(3):
                    pts.append(pari.elladd(E, pts[-1], Sp))
                if any(len(q) == 1 for q in pts):
                    continue
                ds = [M(q[0]) / abc for q in pts]
                S7 = [a, b, c] + ds
                ext = all(issq(a*d+1) and issq(b*d+1) and issq(c*d+1) for d in ds)
                print("root", r["m"], [str(t) for t in (a, b, c)], "X=", X, "ext", ext,
                      "distinct", len(set(S7)) == 7 and 0 not in ds, "missing", len(missing(S7)),
                      [str(d) for d in ds], flush=True)
print("linear roots tested", tested)
