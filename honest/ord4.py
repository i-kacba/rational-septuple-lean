"""4-cycle construction: triples {a,b,c} with S'=[1,rst] of order 4 on E'.

Derivation: x(2S') = lambda^2 - r^2 - s^2 - t^2 + 1 with lambda = (s^2t^2+r^2t^2+r^2s^2)/(2rst).
2S' = (-ab,0)  <=>  (r^2(s^2+t^2) - s^2t^2)^2 = 0  <=>  1/r^2 = 1/s^2 + 1/t^2
(r^2=ab+1, s^2=ac+1, t^2=bc+1; symmetric variants for the other 2-torsion points).
Then for T in P'+2E', {a,b,c, x(T)/abc, x(T+S')/abc, x(T+2S')/abc, x(T+3S')/abc} satisfies
19 of 21 conditions identically (Prop. 1 of DKMS for adjacent pairs); the two diagonals
x(T)x(T+2S')+abc^2 and x(T+S')x(T+3S')+abc^2 must be squares.  We search T.

Triples: p=(1-m^2)/(1+m^2), q=2m/(1+m^2) (p^2+q^2=1), s=r/p, t=r/q, need
(r^2-1)(r^2-p^2)(r^2-q^2) square (genus-2 curve in r; PARI hyperellratpoints).
Usage: ord4.py out.jsonl M rbound wi nw
"""
import sys, os, json, itertools, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
import ec
from ec import pari, P, M
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt


def triples(mlist, rbound):
    seen = set()
    for m in mlist:
        p = (1 - m * m) / (1 + m * m); q = 2 * m / (1 + m * m)
        if p == 0 or q == 0:
            continue
        pol = pari(f"(x^2-1)*(x^2-({p})^2)*(x^2-({q})^2)")
        pol = pol * pari.denominator(pari.content(pol))
        try:
            alarm(30)
            pts = pari.hyperellratpoints(pol, rbound)
            cancel_alarm()
        except AlarmInterrupt:
            continue
        for pt in pts:
            r = M(pt[0])
            if r in (0, 1, -1, p, -p, q, -q):
                continue
            s = r / p; t = r / q
            a2 = (r * r - 1) * (s * s - 1) / (t * t - 1)
            if not issq(a2) or a2 == 0:
                continue
            a = qsqrt(a2)
            b = (r * r - 1) / a; c = (s * s - 1) / a
            if len({a, b, c}) < 3 or 0 in (a, b, c):
                continue
            key = frozenset(map(abs, (a, b, c)))
            if key in seen:
                continue
            seen.add(key)
            yield m, (a, b, c)


def cycle_search(a, b, c, tl=30):
    E = ec.triple_curve(a, b, c)
    rst = qsqrt((a*b+1)*(a*c+1)*(b*c+1))
    Sp = [P(mpq(1)), P(rst)]
    order = int(pari.ellorder(E, Sp))
    alarm(tl)
    try:
        r, R, gens, tpts = ec.mw_basis(E)
    finally:
        cancel_alarm()
    rank = len(gens)
    N = {0: 0, 1: 20, 2: 7, 3: 4, 4: 3}.get(rank, 2)
    abc = a * b * c
    tors = list(pari.elltors(E)[1])
    res = {"order_S": order, "rank": rank, "ub": int(R), "tors": [int(x) for x in tors],
           "n7": 0, "diag1": [], "diag2": [], "SEPTUPLE": []}
    seen = set()
    mult = []
    for g in gens:
        mm = {0: pari("[0]")}
        for k in range(1, N + 1):
            mm[k] = pari.ellmul(E, g, k); mm[-k] = pari.ellneg(E, mm[k])
        mult.append(mm)
    for co in itertools.product(range(-N, N + 1), repeat=rank):
        S0 = pari("[0]")
        for mm, k in zip(mult, co):
            if k:
                S0 = pari.elladd(E, S0, mm[k])
        for tp in tpts:
            T = pari.elladd(E, S0, tp)
            pts = [T]
            for k in range(3):
                pts.append(pari.elladd(E, pts[-1], Sp))
            if any(len(x) == 1 for x in pts):
                continue
            ds = [M(x[0]) / abc for x in pts]
            if not all(issq(a*d+1) and issq(b*d+1) and issq(c*d+1) for d in ds):
                continue
            S7 = [a, b, c] + ds
            if 0 in ds or len(set(S7)) < 7:
                continue
            key = frozenset(ds)
            if key in seen:
                continue
            seen.add(key)
            res["n7"] += 1
            miss = missing(S7)
            if len(miss) == 0:
                res["SEPTUPLE"].append([str(x) for x in S7])
            elif len(miss) == 1:
                res["diag1"].append({"set": [str(x) for x in S7], "missing": [str(x) for x in miss[0]]})
            elif len(miss) > 2:
                res.setdefault("unexpected", []).append([str(x) for x in S7])
    return res


if __name__ == "__main__":
    outp, Mb, rb, wi, nw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    ms = sorted({mpq(p, q) for q in range(1, Mb + 1) for p in range(1, Mb + 1) if gcd(p, q) == 1 and p < q},
                key=height)
    fo = open(outp, "a")
    for m, (a, b, c) in triples(ms[wi::nw], rb):
        t0 = time.time()
        try:
            res = cycle_search(a, b, c)
        except AlarmInterrupt:
            print("timeout", m, flush=True); continue
        except Exception as e:
            print("err", m, repr(e), flush=True); continue
        res.update({"m": str(m), "triple": [str(a), str(b), str(c)], "sec": round(time.time() - t0, 1)})
        fo.write(json.dumps(res) + "\n"); fo.flush()
        print(f"m={m} triple={[str(a),str(b),str(c)]} ordS={res['order_S']} tors={res['tors']} rank={res['rank']}/{res['ub']} "
              f"n7={res['n7']} almost={len(res['diag1'])} SEPT={len(res['SEPTUPLE'])} unexpected={len(res.get('unexpected',[]))}", flush=True)
        if res["SEPTUPLE"]:
            print("!!!!! SEPTUPLE", res["SEPTUPLE"], flush=True)
