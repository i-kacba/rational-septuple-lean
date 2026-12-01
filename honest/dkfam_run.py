"""Analyse specific DK sub-families (m,e,n,f) with dkfam.analyze."""
import sys, os, json, itertools, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dkfam
from dkfam import pari, t, s
out = open(sys.argv[1], "a")
for c in sys.argv[2:]:
    m, e, n, f = map(int, c.split(","))
    t0 = time.time()
    X4, info = dkfam.family(m, e, n, f)
    if X4 is None:
        print(c, "skip", info, flush=True); continue
    Q4 = [pari.subst(x, t, s) if pari.variable(x) == t else x for x in X4]
    sq = [dkfam.rsqrt(Q4[i]*Q4[j]+1) for i, j in itertools.combinations(range(4), 2)]
    X = Q4 + dkfam.reg5(Q4, sq)
    vals = [pari.subst(x, s, pari(37)/11) for x in X]
    if any(v == 0 for v in vals) or len(set(map(str, vals))) < 6:
        print(c, "degenerate", flush=True); continue
    degs = [int(pari.poldegree(pari.numerator(x), s)) for x in X]
    res = dkfam.analyze(X)
    out.write(json.dumps({"combo": [m, e, n, f], "subs": info, "degs": degs,
                          "example_s=37/11": [str(v) for v in vals], "cands": res}) + "\n"); out.flush()
    best = max(len(r["ident"]) for r in res)
    low = sorted((sum(x[2] for x in r["rest"]), r["cand"], len(r["ident"]), [x[2] for x in r["rest"]]) for r in res)[:5]
    print(c, "subs", info, "degs", degs, "max_ident", best, "lowest", low, f"{time.time()-t0:.0f}s", flush=True)
