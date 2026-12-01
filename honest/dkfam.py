"""Scan one-parameter sextuple families inside the Dujella-Kazalicki (Piezas) variety and
analyse every candidate 7th element symbolically.

DK (arXiv:1609.06986): E_t: S^2 = T^3 - 2(2t^2-t+1)/(t-1) T^2 + (2t-1)^2(t+1)^2/(t-1)^2 T,
P (infinite order) <-> (t12,t34) = (t, t/(t-1)), R of order 4; MW(E/Q(t)) = <P,R>.
Q2 = m P + e R, Q3 = n P + f R give (t13,t24), (t14,t23) on D: (x^2-1)(y^2-1) = m'.
The quadruple a^2=(t12^2-1)(t13^2-1)/(t23^2-1), b=(t12^2-1)/a, c=(t13^2-1)/a, d=(t14^2-1)/a
plus its two regular fifths is a sextuple once a is rational (Prop. 4: square class of a^2 is
1, 2t-1, t^2-1 or (t^2-1)(2t-1)); we base-change t -> t(s) when needed.

For each family: candidates = regular fifths of the 15 sub-quadruples and regular fourths of
the 20 sub-triples; for each candidate we list which of the 6 conditions are identically
square, and the genus of each remaining condition y^2 = core(g*x_i+1)(s).
Usage: dkfam.py out.jsonl M
"""
import sys, os, json, itertools, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import mpq, issq
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt

t = pari('t'); s = pari('s')


def rsqrt(F):
    F = pari(F)
    if F == 0:
        return pari(0)
    n, d = pari.numerator(F), pari.denominator(F)
    r1 = pari(f"my(r); if(issquare({n}, &r), r, 0)")
    r2 = pari(f"my(r); if(issquare({d}, &r), r, 0)")
    if r1 == 0 or r2 == 0:
        return None
    return r1 / r2


def core(F):
    """squarefree polynomial part (with constant) of num*den."""
    S = pari.numerator(F) * pari.denominator(F)
    fa = pari.factor(S)
    c = pari(1)
    for p_, e in zip(fa[0], fa[1]):
        if int(e) % 2 == 1:
            c *= p_
    cst = S / pari.factorback(fa)
    # reduce constant mod squares
    if str(pari.type(cst)) in ('t_INT', 't_FRAC'):
        cst = pari.core(pari.numerator(cst) * pari.denominator(cst))
    return c, cst


def genus_of(F, var):
    c, cst = core(F)
    deg = int(pari.poldegree(c, var))
    return deg, max(0, (deg + 1) // 2 - 1), cst


def dk_curve():
    A2 = -2 * (2*t*t - t + 1) / (t - 1)
    A4 = (2*t - 1)**2 * (t + 1)**2 / (t - 1)**2
    E = pari.ellinit([0, A2, 0, A4, 0])
    P = [(2*t-1)**2*(t+1)/(t-1), 2*t*(2*t-1)**2*(t+1)/(t-1)]
    R = [(t+1)*(2*t-1)/(t-1), 2*(t+1)*(2*t-1)/(t-1)]
    return E, P, R


def toD(Q, mp):
    T, S = Q[0], Q[1]
    x = S / (2 * T)
    y = (T - 2 * x * x + 2 - mp) / (2 * (x * x - 1))
    return x, y


def family(m, e, n, f):
    E, P, R = dk_curve()
    mp = (2*t*t + t - 1) / (t - 1)
    def comb(k, j):
        Q = pari.ellmul(E, P, k)
        if j:
            Q = pari.elladd(E, Q, pari.ellmul(E, R, j))
        return Q
    Q2, Q3 = comb(m, e), comb(n, f)
    if len(Q2) == 1 or len(Q3) == 1:
        return None, "torsion"
    x2, y2 = toD(Q2, mp); x3, y3 = toD(Q3, mp)
    t12s, t13s, t14s, t23s = t*t, x2*x2, x3*x3, y3*y3
    a2 = (t12s - 1) * (t13s - 1) / (t23s - 1)
    c, cst = core(a2)
    # base change
    subs = None
    cpol = c * cst
    if pari.poldegree(c, t) == 0:
        subs = t
    else:
        # c*cst must be made a square: try the four DK square classes up to constants
        fa = pari.factor(c)
        lin = [p for p in fa[0]]
        if c == pari.pollead(c) * (t - pari('1/2')) or pari.poldegree(c) == 1:
            # cst*(alpha t + beta) = square -> t = (s^2/(cst*alpha) - beta/alpha)
            al = pari.polcoef(c, 1, t); be = pari.polcoef(c, 0, t)
            k = cst * al
            subs = (s*s / k - be / al)
        elif pari.poldegree(c) == 2:
            # cst*(q2 t^2 + q1 t + q0) = square: need a rational point; try small t
            pt = None
            for num in range(-30, 31):
                for den in range(1, 12):
                    tv = pari(num) / den
                    v = pari.subst(cpol, t, tv)
                    if v != 0 and pari.issquare(v):
                        pt = (tv, pari(f"sqrtint(numerator({v}))/sqrtint(denominator({v}))"))
                        break
                if pt:
                    break
            if pt is None:
                return None, f"no point on conic {cpol}"
            # line through pt: t = tv + 1/s'; parametrize conic y^2 = cpol(t) via y = y0 + s*(t - tv)
            tv, y0 = pt
            # (y0 + s (t-tv))^2 = cpol(t) -> quadratic in t with root tv; other root:
            q2 = pari.polcoef(cpol, 2, t); q1 = pari.polcoef(cpol, 1, t)
            # cpol(t) - (y0+s(t-tv))^2 = (q2 - s^2) t^2 + ... ; sum of roots = -(q1 - 2 s y0 + 2 s^2 tv)/(q2 - s^2)
            ssum = -(q1 - (2*s*y0 - 2*s*s*tv)) / (q2 - s*s)
            subs = ssum - tv
        else:
            return None, f"square class degree {pari.poldegree(c)}"
    X4 = []
    a2s = pari.subst(a2, t, subs)
    a = rsqrt(a2s)
    if a is None:
        return None, "a not square after base change"
    ab = pari.subst(t12s - 1, t, subs); ac = pari.subst(t13s - 1, t, subs); ad = pari.subst(t14s - 1, t, subs)
    A, B, C, D = a, ab / a, ac / a, ad / a
    return [A, B, C, D], str(subs)


def reg5(Q4, sq):
    a, b, c, d = Q4
    p = a*b*c*d
    if p == 1:
        return []
    Rr = 1
    for v in sq:
        Rr *= v
    s1 = a+b+c+d; s3 = a*b*c+a*b*d+a*c*d+b*c*d
    return [(s1*(p+1) + 2*s3 + sg*2*Rr) / (p-1)**2 for sg in (1, -1)]


def analyze(X):
    lab = "abcdef"
    sq = {}
    for i, j in itertools.combinations(range(6), 2):
        r = rsqrt(X[i]*X[j] + 1)
        if r is None:
            return None
        sq[(i, j)] = sq[(j, i)] = r
    cands = []
    for Q in itertools.combinations(range(6), 4):
        for k, g in enumerate(reg5([X[i] for i in Q], [sq[p] for p in itertools.combinations(Q, 2)])):
            cands.append(("Q" + "".join(lab[i] for i in Q) + "+-"[k], g))
    for T3 in itertools.combinations(range(6), 3):
        a_, b_, c_ = [X[i] for i in T3]
        Rr = sq[(T3[0], T3[1])] * sq[(T3[0], T3[2])] * sq[(T3[1], T3[2])]
        for k, sg in enumerate((1, -1)):
            cands.append(("T" + "".join(lab[i] for i in T3) + "+-"[k], a_ + b_ + c_ + 2*a_*b_*c_ + sg*2*Rr))
    out = []
    for name, g in cands:
        if g == 0 or any(g == X[i] for i in range(6)):
            continue
        ident, rest = [], []
        for i in range(6):
            F = g*X[i] + 1
            if F == 0:
                ident.append(lab[i] + "0")
            elif rsqrt(F) is not None:
                ident.append(lab[i])
            else:
                deg, gen, cst = genus_of(F, s)
                rest.append([lab[i], deg, gen])
        out.append({"cand": name, "ident": ident, "rest": rest})
    return out


if __name__ == "__main__":
    outp, Mx = sys.argv[1], int(sys.argv[2])
    fo = open(outp, "a")
    seen = set()
    combos = []
    for m in range(-Mx, Mx + 1):
        for n in range(-Mx, Mx + 1):
            for e in range(4):
                for f in range(4):
                    combos.append((m, e, n, f))
    combos.sort(key=lambda c: (abs(c[0]) + abs(c[2]), c))
    wi, nw = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    for (m, e, n, f) in combos[wi::nw]:
        t0 = time.time()
        try:
            alarm(300)
            X4, info = family(m, e, n, f)
            if X4 is None:
                cancel_alarm(); continue
            A, B, C, D = [pari.subst(x, t, s) if pari.variable(x) == t else x for x in X4]
            Q4 = [A, B, C, D]
            # regular fifths
            sq = [rsqrt(Q4[i]*Q4[j] + 1) for i, j in itertools.combinations(range(4), 2)]
            if any(v is None for v in sq):
                cancel_alarm(); print("not a quadruple", m, e, n, f, flush=True); continue
            ef = reg5(Q4, sq)
            X = Q4 + ef
            # nondegeneracy check at random s
            okv = True
            for _ in range(3):
                sv = pari(random.randint(3, 97)) / random.randint(2, 31)
                vals = [pari.subst(x, s, sv) for x in X]
                if any(v == 0 for v in vals) or len(set(str(v) for v in vals)) < 6:
                    okv = False
            if not okv:
                cancel_alarm(); continue
            key = tuple(sorted(str(pari.subst(x, s, pari('7/3'))).lstrip('-') for x in X))
            if key in seen:
                cancel_alarm(); continue
            seen.add(key)
            res = analyze(X)
            cancel_alarm()
        except AlarmInterrupt:
            print("timeout", m, e, n, f, flush=True); continue
        except Exception as ex:
            cancel_alarm()
            import traceback; print("err", m, e, n, f, repr(ex)[:120], traceback.format_exc().strip().splitlines()[-3][:160], flush=True); continue
        if res is None:
            print("not sextuple", m, e, n, f, flush=True); continue
        best = max(len(r["ident"]) for r in res)
        low = sorted(((sum(x[2] for x in r["rest"]), r["cand"], len(r["ident"]), [x[2] for x in r["rest"]]) for r in res))[:4]
        degs = [int(pari.poldegree(pari.numerator(x), s)) for x in X]
        fo.write(json.dumps({"combo": [m, e, n, f], "subs": info, "degs": degs, "cands": res}) + "\n"); fo.flush()
        print(f"(m,e,n,f)=({m},{e},{n},{f}) subs={info} degs={degs} max_ident={best} lowest(sumgenus,cand,ident,genera)={low} {time.time()-t0:.1f}s", flush=True)
