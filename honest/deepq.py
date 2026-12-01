"""Deep E* extension search for special quadruples (many known extensions)."""
import sys, os, itertools, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
import qext
QS = {
 "gibbs6a": "81/1400 5696/4725 2875/168 4928/3",
 "gibbs6b": "152/357 2665/2856 3906/17 1224/12943",
 "dkp3way": "11825/2016 51200/693 9163/92160 497/990",
}
npts = int(sys.argv[1])
for name, qs in QS.items():
    Q = [mpq(x) for x in qs.split()]
    t = time.time()
    rank, nv, ex = qext.quad_extensions(*Q, npts=npts, tl=120)
    es = sorted(ex, key=height)
    edges = [(str(x), str(y)) for x, y in itertools.combinations(es, 2) if ok(x, y)]
    tri = [(str(x), str(y), str(z)) for x, y, z in itertools.combinations(es, 3) if ok(x, y) and ok(x, z) and ok(y, z)]
    print(json.dumps({"name": name, "quad": qs, "rank": rank, "vecs": nv, "ext": [str(e) for e in es],
                      "edges": edges, "TRIANGLES": tri, "sec": round(time.time() - t, 1)}), flush=True)
