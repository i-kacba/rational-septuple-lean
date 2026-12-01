"""Mass-generate Piezas-type sextuples from the Dujella-Kazalicki variety and run
regular-extension closure on each.

For t: m' = (2t^2+t-1)/(t-1), D: (x^2-1)(y^2-1) = m',
E_t: S^2 = T^3 - 2(2t^2-t+1)/(t-1) T^2 + (2t-1)^2(t+1)^2/(t-1)^2 T,
P <-> (t12,t34) = (t, t/(t-1)).  Points Q2,Q3 in E_t(Q) give (t13,t24),(t14,t23) and the
quadruple a^2=(t12^2-1)(t13^2-1)/(t23^2-1), b=(t12^2-1)/a, c=(t13^2-1)/a, d=(t14^2-1)/a;
its two regular extensions e,f complete a sextuple (Piezas' criterion holds for (ab|cd)).
Usage: dkgen.py out_prefix B worker_index n_workers
"""
import sys, os, json, itertools, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
from ec import pari, P, M
import closure


def tvals(B):
    out = []
    for q in range(1, B + 1):
        for p in range(-B, B + 1):
            if gcd(abs(p), q) != 1 or p == 0:
                continue
            t = mpq(p, q)
            if t in (1, -1, mpq(1, 2)):
                continue
            out.append(t)
    out.sort(key=height)
    return out


def dpoints(t, maxpts=120):
    mp = (2 * t * t + t - 1) / (t - 1)
    A2 = -2 * (2 * t * t - t + 1) / (t - 1)
    A4 = (2 * t - 1) ** 2 * (t + 1) ** 2 / (t - 1) ** 2
    E = pari.ellinit([0, P(A2), 0, P(A4), 0])
    r = pari.ellrank(E)
    gens = list(r[3])
    rank = len(gens)
    tors = pari.elltors(E)
    tg, to = list(tors[2]), list(tors[1])
    tpts = [pari("[0]")]
    for g, o in zip(tg, to):
        new = []
        for p0 in tpts:
            q = p0
            for k in range(int(o)):
                new.append(q)
                q = pari.elladd(E, q, g)
        tpts = new
    N = {0: 0, 1: 16, 2: 6, 3: 3, 4: 2}.get(rank, 1)
    pts = {}
    for co in itertools.product(range(-N, N + 1), repeat=rank):
        S = pari("[0]")
        for g, k in zip(gens, co):
            if k:
                S = pari.elladd(E, S, pari.ellmul(E, g, k))
        for tp in tpts:
            Qp = pari.elladd(E, S, tp)
            if len(Qp) == 1:
                continue
            T, Sv = M(Qp[0]), M(Qp[1])
            if T == 0:
                continue
            x = Sv / (2 * T)
            if x * x == 1:
                continue
            y = (T - 2 * x * x + 2 - mp) / (2 * (x * x - 1))
            key = (x * x, y * y)
            h = sum(abs(c) for c in co)
            if key not in pts or pts[key][0] > h:
                pts[key] = (h, co)
    keys = sorted(pts, key=lambda k: pts[k][0])[:maxpts]
    return mp, rank, keys


def run_t(t):
    mp, rank, keys = dpoints(t)
    t12s, t34s = t * t, (t / (t - 1)) ** 2
    ab = t12s - 1
    sexts = []
    for (x2, y2), (u2, v2) in itertools.permutations(keys, 2):
        # Q2 -> (t13,t24) = (x,y); Q3 -> (t14,t23) = (u,v)
        if v2 == 1:
            continue
        a2 = ab * (x2 - 1) / (v2 - 1)
        if not issq(a2) or a2 == 0:
            continue
        a = qsqrt(a2)
        b, c, d = ab / a, (x2 - 1) / a, (u2 - 1) / a
        Q4 = [a, b, c, d]
        if len(set(Q4)) < 4 or 0 in Q4:
            continue
        ef = reg_ext_quad(a, b, c, d)
        if len(ef) < 2:
            continue
        S = Q4 + ef
        if 0 in S or len(set(S)) < 6:
            continue
        sexts.append(S)
    return mp, rank, len(keys), sexts


if __name__ == "__main__":
    pref, B, wi, nw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    ts = tvals(B)[wi::nw]
    fh = open(f"{pref}_hits_{wi}.jsonl", "a")
    fs = open(f"{pref}_sext_{wi}.txt", "a")
    tot = 0
    for t in ts:
        t0 = time.time()
        try:
            mp, rank, npts, sexts = run_t(t)
        except Exception as e:
            print("err", t, e, flush=True)
            continue
        seen = set()
        nh = 0
        for S in sexts:
            key = frozenset(S)
            if key in seen:
                continue
            seen.add(key)
            if not is_tuple(S):
                continue
            fs.write(f"{t}\t" + " ".join(str(x) for x in S) + "\n")
            res = closure.process({"src": f"dk_t={t}", "set": [str(x) for x in S]})
            if res["hits"]:
                nh += 1
                fh.write(json.dumps(res) + "\n")
                fh.flush()
                for h in res["hits"]:
                    if "SEPTUPLE" in h:
                        print("!!!!! SEPTUPLE", t, h, flush=True)
        tot += len(seen)
        print(f"t={t} rank={rank} pts={npts} sext={len(seen)} hits={nh} tot={tot} {time.time()-t0:.1f}s", flush=True)
