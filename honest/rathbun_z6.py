"""DKMS-type triples (3S'=O) inside Rathbun's sextuples: compat graph on their extension
cosets; record non-structural edges and 4-cliques."""
import sys, json, itertools
sys.path.insert(0, '.')
from dt import *
from dkms_graph import graph_for
from cysignals.alarm import AlarmInterrupt

def dkms3(a, b, c):
    return (-a**4*b**2*c**2 + 2*a**3*b**3*c**2 + 2*a**3*b**2*c**3 - a**2*b**4*c**2 + 2*a**2*b**3*c**3
            - a**2*b**2*c**4 + 12*a**2*b**2*c**2 + 6*a**2*b*c + 6*a*b**2*c + 6*a*b*c**2 + 4*a*b + 4*a*c + 4*b*c + 3) == 0
seen = set(); out = open("rathbun_z6.jsonl", "w")
for l in open("seeds_rathbun.jsonl"):
    r = json.loads(l); S = [mpq(x) for x in r["set"]]
    for T in itertools.combinations(S, 3):
        if not dkms3(*T): continue
        k = frozenset(abs(x) for x in T)
        if k in seen: continue
        seen.add(k)
        try:
            res = graph_for(*T)
        except (AlarmInterrupt, Exception) as e:
            print("skip", r["src"], repr(e)[:60], flush=True); continue
        res.update({"src": r["src"], "triple": [str(x) for x in T]})
        out.write(json.dumps(res) + "\n"); out.flush()
        print(r["src"], [str(x) for x in T], f"rank={res['rank']} pts={res['npts']} edges={res['nedges']} nonstruct={len(res['nonstruct'])} four={len(res['four'])}", flush=True)
print("distinct Z6 triples", len(seen))
