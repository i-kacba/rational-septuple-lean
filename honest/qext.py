"""Extensions of a rational Diophantine quadruple via Dujella's curve
E*: t^2 = s(s+(b-a)(d-c))(s+(c-a)(d-b)).
Every extension e of {a,b,c,d} gives a point with s = (de+1)(b-a)(c-a)/(ae+1); conversely
e = (K - s)/(a s - d K), K=(b-a)(c-a).  We enumerate E*(Q) points of small canonical height
(qfminim on the height-pairing matrix) and keep the s that give genuine extensions.

As a closure search: for a base set S (sextuple or 7-set with one missing pair), for every
Diophantine sub-quadruple, find extensions and test them against the rest of S.
Usage: qext.py in.jsonl out.jsonl [--npts N] [--workers W]
"""
import sys, os, json, itertools, time
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
NPTS = 3000


def quad_extensions(a, b, c, d, npts=None, tl=20):
    from ec import pari, P, M
    from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt
    npts = npts or NPTS
    K = (b - a) * (c - a)
    A1 = (b - a) * (d - c); A2 = (c - a) * (d - b)
    E = pari.ellinit([0, P(A1 + A2), 0, P(A1 * A2), 0])
    alarm(tl)
    try:
        r = pari.ellrank(E)
    finally:
        cancel_alarm()
    gens = list(r[3])
    rank = len(gens)
    if rank:
        alarm(tl)
        try:
            gens = list(pari.ellsaturation(E, r[3], 50))
        except AlarmInterrupt:
            pass
        finally:
            cancel_alarm()
    tors = pari.elltors(E)
    tpts = [pari("[0]")]
    for g, o in zip(list(tors[2]), list(tors[1])):
        new = []
        for p0 in tpts:
            q = p0
            for k in range(int(o)):
                new.append(q); q = pari.elladd(E, q, g)
        tpts = new
    vecs = [[0] * rank]
    if rank:
        import math
        H = pari.ellheightmatrix(E, gens)
        # choose B so that #{v: v^T H v <= B} ~ npts: vol(ball_r(sqrt B))/sqrt(det H)
        det = float(pari.matdet(H))
        Vr = math.pi ** (rank / 2) / math.gamma(rank / 2 + 1)
        bnd = (npts * math.sqrt(max(det, 1e-300)) / Vr) ** (2.0 / rank)
        alarm(tl)
        try:
            res = pari.qfminim(H, bnd, 2 * npts, 2)
            V = res[2]
            vecs += [[int(V[i, j]) for i in range(rank)] for j in range(int(pari.matsize(V)[1]))]
        except AlarmInterrupt:
            pass
        finally:
            cancel_alarm()
        vecs += [[-x for x in v] for v in vecs[1:]]
    import time as _t
    t_end = _t.time() + tl
    out = {}
    for v in vecs:
        if _t.time() > t_end:
            break
        Pt = pari("[0]")
        for g, k in zip(gens, v):
            if k:
                Pt = pari.elladd(E, Pt, pari.ellmul(E, g, k))
        for tp in tpts:
            Q = pari.elladd(E, Pt, tp)
            if len(Q) == 1:
                continue
            s = M(Q[0])
            den = a * s - d * K
            if den == 0:
                continue
            e = (K - s) / den
            if e == 0 or e in (a, b, c, d) or e in out:
                continue
            if issq(a*e+1) and issq(b*e+1) and issq(c*e+1) and issq(d*e+1):
                out[e] = v
    return rank, len(vecs), out


def process(item):
    from cysignals.alarm import AlarmInterrupt
    src, S = item["src"], [mpq(x) for x in item["set"]]
    t0 = time.time()
    Sset = set(S)
    six = [K for K in itertools.combinations(S, 6)
           if all(ok(x, y) for x, y in itertools.combinations(K, 2))]
    hits, info = [], []
    allext = {}
    for Q4 in itertools.combinations(S, 4):
        if not all(ok(x, y) for x, y in itertools.combinations(Q4, 2)):
            continue
        try:
            rank, nv, ex = quad_extensions(*Q4, tl=int(os.environ.get("QEXT_TL", "20")))
        except AlarmInterrupt:
            info.append("timeout"); continue
        except Exception as e:
            info.append("err"); continue
        info.append(f"r{rank}:{len(ex)}")
        for e in ex:
            if e in Sset:
                continue
            allext.setdefault(e, set()).add(Q4)
    for e in allext:
        C = [s for s in S if ok(e, s)]
        if len(C) < 5:
            continue
        rec = {"d": str(e), "ncompat": len(C), "zero": any(e*s+1 == 0 for s in C)}
        best = 0
        for k in range(len(C), 4, -1):
            for sub in itertools.combinations(C, k):
                if all(ok(x, y) for x, y in itertools.combinations(sub, 2)):
                    best = k; break
            if best:
                break
        rec["clique"] = best
        if best >= 6:
            rec["SEPTUPLE"] = True
        alm = []
        for K6 in six:
            inter = [x for x in K6 if x in C]
            if len(inter) == 5:
                alm.append({"six": [str(x) for x in K6], "miss_with": str([x for x in K6 if x not in C][0])})
        if alm:
            rec["almost"] = alm
        if best >= 5 or alm:
            hits.append(rec)
    # extension graph per base set: new elements pairwise
    return {"src": src, "set": item["set"], "info": info, "next": len(allext), "hits": hits,
            "sec": round(time.time() - t0, 1)}


def init(n):
    global NPTS
    NPTS = n


if __name__ == "__main__":
    inp, outp = sys.argv[1], sys.argv[2]
    npts = int(sys.argv[sys.argv.index("--npts") + 1]) if "--npts" in sys.argv else 3000
    workers = int(sys.argv[sys.argv.index("--workers") + 1]) if "--workers" in sys.argv else 4
    items = [json.loads(l) for l in open(inp)]
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            try: done.add(json.loads(l)["src"])
            except Exception: pass
    items = [it for it in items if it["src"] not in done]
    print(f"{len(items)} items npts={npts} workers={workers}", flush=True)
    with Pool(workers, initializer=init, initargs=(npts,)) as pool, open(outp, "a") as fo:
        n = 0
        for res in pool.imap_unordered(process, items, chunksize=1):
            fo.write(json.dumps(res) + "\n"); fo.flush(); n += 1
            for h in res["hits"]:
                if h.get("SEPTUPLE"):
                    print("!!!!! SEPTUPLE", res["src"], h, flush=True)
            if n % 10 == 0:
                print(n, "done", flush=True)
