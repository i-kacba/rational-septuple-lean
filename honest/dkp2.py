"""DKP (arXiv:1904.00348) two-parameter quintuple family {a1..a5}(t1,u) containing two regular
quadruples {a1,a2,a3,a4}, {a1,a2,a3,a5}.  For fixed u, every regular extension g of a
sub-quadruple misses exactly one condition (with the 5th element); that condition is a curve in
t1.  We compute its genus symbolically and, for genus <= 1 (and small genus 2), search rational
t1 with hyperellratpoints; every hit is a sextuple.  Then pairs of hits at the same (u,t1) give
almost-septuples, and we test the remaining condition (septuple).
Usage: dkp2.py out.jsonl B wi nw   (u = p/q, height <= B)
"""
import sys, os, json, itertools, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
from ec import pari, P, M
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt

T = pari('t')


def quint(t1, t2, t3):
    D = (-1 + t1*t2*t3) * (1 + t1*t2*t3)
    a1 = 2*t1*(1 + t1*t2*(1 + t2*t3)) / D
    a2 = 2*t2*(1 + t2*t3*(1 + t3*t1)) / D
    a3 = 2*t3*(1 + t3*t1*(1 + t1*t2)) / D
    a4 = -2*(1 - t3 + t2*t3)*(t3*t1 + 1 - t1)*(-t2 + 1 + t1*t2)*(-1 + t1*t2*t3) / (1 + t1*t2*t3)**3
    a5 = 2*(t3 + t2*t3 + 1)*(t3*t1 + t1 + 1)*(1 + t2 + t1*t2)*(1 + t1*t2*t3) / (-1 + t1*t2*t3)**3
    return [a1, a2, a3, a4, a5]


def u_params(u):
    t3 = (16 - u*u) / (6*u)
    t2 = (u*u + 10*u + 16) / ((u - 4)*(u + 4))
    return t2, t3


def rsqrt(F):
    n, d = pari.numerator(F), pari.denominator(F)
    r1 = pari(f"my(r); if(issquare({n}, &r), r, 0)")
    r2 = pari(f"my(r); if(issquare({d}, &r), r, 0)")
    if (r1 == 0 and n != 0) or r2 == 0:
        return None
    return r1 / r2


def core_poly(F):
    s = pari.numerator(F) * pari.denominator(F)
    fa = pari.factor(s)
    c = pari.content(s)
    core = pari(1)
    for p, e in zip(fa[0], fa[1]):
        if int(e) % 2 == 1 and pari.poldegree(p) > 0:
            core *= p
    # constant square class
    lc = pari.pollead(s) / pari.pollead(pari.factorback(fa)) if False else None
    return core


def run_u(u, bound=3000):
    t2, t3 = u_params(u)
    X = quint(T, P(t2), P(t3))
    sq = {}
    for i, j in itertools.combinations(range(5), 2):
        r = rsqrt(X[i]*X[j] + 1)
        if r is None:
            return {"u": str(u), "error": f"not quintuple {i}{j}"}
        sq[(i, j)] = r
    cands = []
    for Q4 in itertools.combinations(range(5), 4):
        other = [k for k in range(5) if k not in Q4][0]
        a, b, c, d = [X[k] for k in Q4]
        p = a*b*c*d
        R = 1
        for i, j in itertools.combinations(Q4, 2):
            R *= sq[(i, j)]
        s1 = a + b + c + d; s3 = a*b*c + a*b*d + a*c*d + b*c*d
        for sg in (1, -1):
            g = (s1*(p + 1) + 2*s3 + sg*2*R) / (p - 1)**2
            cands.append((Q4, other, sg, g))
    out = {"u": str(u), "cands": [], "hits": []}
    for Q4, other, sg, g in cands:
        if g == 0 or any(g == X[k] for k in range(5)):
            out["cands"].append([list(Q4), other, sg, "trivial"])
            continue
        F = g*X[other] + 1
        if F == 0:
            continue
        if rsqrt(F) is not None:
            out["cands"].append([list(Q4), other, sg, "IDENTICAL"])
            continue
        # squarefree part: numerator*denominator with even-exponent factors removed
        s = pari.numerator(F) * pari.denominator(F)
        fa = pari.factor(s)
        core = pari(1)
        for p_, e in zip(fa[0], fa[1]):
            if int(e) % 2 == 1:
                core *= p_
        # constant factor of s that is not in fa (content); include sign/constant class
        cst = s / pari.factorback(fa)
        core = core * cst
        deg = int(pari.poldegree(core))
        genus = max(0, (deg + 1)//2 - 1)
        out["cands"].append([list(Q4), other, sg, deg, genus])
        if genus <= 3 and deg >= 1:
            pol = core * pari.denominator(pari.content(core))**2
            try:
                alarm(20)
                bb = int(os.environ.get("DKP_B1", bound)) if genus <= 1 else int(os.environ.get("DKP_B3", bound))
                pts = pari.hyperellratpoints(pol, bb)
                cancel_alarm()
            except AlarmInterrupt:
                continue
            for pt in pts:
                t1 = M(pt[0])
                out["hits"].append({"Q4": list(Q4), "other": other, "sg": sg, "t1": str(t1)})
    return out


def evaluate(u, t1):
    t2, t3 = u_params(u)
    try:
        X = quint(t1, t2, t3)
    except ZeroDivisionError:
        return None, []
    if 0 in X or len(set(X)) < 5 or not is_tuple(X):
        return None, []
    exts = set()
    for Q4 in itertools.combinations(X, 4):
        for g in reg_ext_quad(*Q4):
            if g != 0 and g not in X and all(ok(g, x) for x in X):
                exts.add(g)
    return X, sorted(exts, key=height)


if __name__ == "__main__":
    outp, B, wi, nw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    us = sorted({mpq(p, q) for q in range(1, B + 1) for p in range(-4*B, 4*B + 1)
                 if p != 0 and gcd(abs(p), q) == 1 and mpq(p, q) not in (4, -4, -2, -8, -20)}, key=height)
    fo = open(outp, "a")
    for u in us[wi::nw]:
        t0 = time.time()
        try:
            res = run_u(u)
        except Exception as e:
            print("err", u, repr(e), flush=True); continue
        if "error" in res:
            print(res, flush=True); continue
        # evaluate each t1 hit: full extension set of the quintuple
        seen_t1 = {}
        for h in res["hits"]:
            seen_t1.setdefault(h["t1"], []).append(h)
        res["quintuples"] = []
        for t1s in seen_t1:
            X, exts = evaluate(u, mpq(t1s))
            if X is None or not exts:
                continue
            rec = {"t1": t1s, "quint": [str(x) for x in X], "exts": [str(e) for e in exts]}
            if len(exts) >= 2:
                pairs = [(str(e), str(f)) for e, f in itertools.combinations(exts, 2) if ok(e, f)]
                rec["SEPTUPLE_pairs"] = pairs
                if pairs:
                    print("!!!!! SEPTUPLE", u, t1s, pairs, flush=True)
            res["quintuples"].append(rec)
        res["sec"] = round(time.time() - t0, 1)
        fo.write(json.dumps(res) + "\n"); fo.flush()
        g = [c for c in res["cands"] if len(c) == 5]
        print(f"u={u} genera={sorted(c[4] for c in g)} ident={sum(1 for c in res['cands'] if c[3]=='IDENTICAL')} "
              f"sext_quints={len(res['quintuples'])} almost={sum(1 for q in res['quintuples'] if len(q['exts'])>=2)} {res['sec']}s", flush=True)
