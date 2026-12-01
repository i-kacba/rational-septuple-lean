"""Closure search: for a base set S (sextuple, or 7-set missing one condition) generate
candidate 7th elements and record new sextuples / almost-septuples / septuples.

Candidates:
  R4: regular extensions of every Diophantine sub-quadruple of S
  R3: regular extensions of every Diophantine sub-triple
  EC: extension points x(T)/abc, T in a coefficient box of E'_{abc}(Q) for sub-triples
      (only when --ec is given; ellrank with an alarm-based timeout)
Usage: closure.py in.jsonl out.jsonl [--ec K] [--workers N]
  in.jsonl lines: {"src": "...", "set": ["p/q", ...]}
"""
import sys, json, itertools, time, os
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *

EC_TRIPLES = 0


def cliques_in(S, members):
    """maximal cliques (as frozensets) of S's compat graph restricted to members (S small)."""
    best = []
    m = list(members)
    for k in range(len(m), 0, -1):
        for sub in itertools.combinations(m, k):
            if all(ok(x, y) for x, y in itertools.combinations(sub, 2)):
                best.append(sub)
        if best:
            return k, best
    return 0, []


def candidates(S):
    out = {}
    n = len(S)
    for Q4 in itertools.combinations(S, 4):
        if all(ok(x, y) for x, y in itertools.combinations(Q4, 2)):
            for g in reg_ext_quad(*Q4):
                out.setdefault(g, "R4")
    for T3 in itertools.combinations(S, 3):
        if all(ok(x, y) for x, y in itertools.combinations(T3, 2)):
            for g in reg_ext_triple(*T3):
                out.setdefault(g, "R3")
    return out


def ec_candidates(S, k, tlimit=int(os.environ.get("CL_TLIMIT", "20"))):
    from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt
    import ec
    out = {}
    triples = [T for T in itertools.combinations(S, 3)
               if all(ok(x, y) for x, y in itertools.combinations(T, 2))]
    triples.sort(key=lambda T: sum(len(str(x)) for x in T))
    info = []
    for T in triples[:k]:
        try:
            alarm(tlimit)
            E = ec.triple_curve(*T)
            r, R, gens, tpts = ec.mw_basis(E)
            cancel_alarm()
        except AlarmInterrupt:
            info.append("timeout")
            continue
        except Exception as e:
            cancel_alarm()
            info.append("err")
            continue
        info.append(f"r{r}/{R}")
        try:
            alarm(tlimit * 3)
            ex = ec.extensions(*T, E=E, gens=gens, tpts=tpts)
            cancel_alarm()
        except AlarmInterrupt:
            info.append("enum-timeout")
            continue
        for d in ex:
            out.setdefault(d, "EC")
    return out, info


def process(item):
    src, S = item["src"], [mpq(x) for x in item["set"]]
    t0 = time.time()
    cand = candidates(S)
    info = []
    if EC_TRIPLES:
        c2, info = ec_candidates(S, EC_TRIPLES)
        for d, v in c2.items():
            cand.setdefault(d, v)
    Sset = set(S)
    six = [K for K in itertools.combinations(S, 6)
           if all(ok(x, y) for x, y in itertools.combinations(K, 2))]
    hits = []
    for d, how in cand.items():
        if d == 0 or d in Sset:
            continue
        C = [s for s in S if ok(d, s)]
        if len(C) < 5:
            continue
        zero = any(d * s + 1 == 0 for s in C)
        k, cl = cliques_in(S, C)
        rec = {"d": str(d), "how": how, "ncompat": len(C), "clique": k, "zero": zero}
        if k >= 6:
            rec["SEPTUPLE"] = [str(x) for x in cl[0]] + [str(d)]
        # almost septuple: a 6-clique K of S with |C cap K| = 5
        alm = []
        for K in six:
            inter = [x for x in K if x in C]
            if len(inter) == 5:
                miss = [x for x in K if x not in C][0]
                alm.append({"six": [str(x) for x in K], "miss_with": str(miss)})
        if alm:
            rec["almost"] = alm
        if k >= 5 or alm:
            hits.append(rec)
    return {"src": src, "set": item["set"], "ncand": len(cand), "info": info,
            "hits": hits, "sec": round(time.time() - t0, 2)}


def init(k):
    global EC_TRIPLES
    EC_TRIPLES = k


if __name__ == "__main__":
    inp, outp = sys.argv[1], sys.argv[2]
    k = 0
    workers = 4
    if "--ec" in sys.argv:
        k = int(sys.argv[sys.argv.index("--ec") + 1])
    if "--workers" in sys.argv:
        workers = int(sys.argv[sys.argv.index("--workers") + 1])
    items = [json.loads(l) for l in open(inp)]
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            try:
                done.add(json.loads(l)["src"])
            except Exception:
                pass
    items = [it for it in items if it["src"] not in done]
    print(f"{len(items)} items, ec={k}, workers={workers}", flush=True)
    with Pool(workers, initializer=init, initargs=(k,)) as pool, open(outp, "a") as fo:
        n = 0
        for res in pool.imap_unordered(process, items, chunksize=1):
            fo.write(json.dumps(res) + "\n")
            fo.flush()
            n += 1
            for h in res["hits"]:
                if "SEPTUPLE" in h:
                    print("!!!!! SEPTUPLE", res["src"], h, flush=True)
            if n % 50 == 0:
                print(n, "done", flush=True)
