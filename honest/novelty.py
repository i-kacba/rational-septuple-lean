"""Collect almost-septuples (20/21) from closure/qext outputs and compare with known lists."""
import json, re, sys, glob
sys.path.insert(0, '.')
from dt import *

def norm(S):
    S = [mpq(x) for x in S]
    a = tuple(sorted(S)); b = tuple(sorted(-x for x in S))
    return min(a, b)

known = set()
txt = open("../lit/skoro4.txt").read()
for s in re.findall(r"\{([^{}]*)\}", txt):
    els = [x.strip() for x in s.split(",") if x.strip()]
    if len(els) == 7: known.add(norm(els))
print("known almost-septuples (up to sign):", len(known))
found = {}
for fn in sys.argv[1:]:
    for l in open(fn):
        r = json.loads(l)
        for h in r["hits"]:
            for a in h.get("almost", []):
                S7 = a["six"] + [h["d"]]
                if len(missing([mpq(x) for x in S7])) != 1: continue
                found.setdefault(norm(S7), r["src"])
new = {k: v for k, v in found.items() if k not in known}
print("almost-septuples found:", len(found), "of which NOT in skoro4:", len(new))
for k, v in new.items():
    print(v, "{" + ", ".join(str(x) for x in k) + "}", "missing", [(str(x), str(y)) for x, y in missing(list(k))])
