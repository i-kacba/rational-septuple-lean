"""For triples {a,b,c} whose E' has torsion Z/2xZ/6 (DKMS), every extension point lies in
a structural triangle {T, T+S', T-S'} (Prop. 1).  A septuple containing {a,b,c} needs a
4-clique among extensions, hence non-structural edges.  Enumerate extension points in a box,
build the compat graph and record every non-structural edge (and any 4-clique).
Usage: dkms_graph.py out.jsonl B wi nw   (triples from the DKMS t-family, t of height <= B)
"""
import sys, os, json, itertools, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dt import *
import ec
from ec import pari, P, M
from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt


def dkms_triple(t):
    a = 18*t*(t**2-1) / ((t**2-6*t+1)*(t**2+6*t+1))
    b = (t-1)*(t**2+6*t+1)**2 / (6*t*(t+1)*(t**2-6*t+1))
    c = (t+1)*(t**2-6*t+1)**2 / (6*t*(t-1)*(t**2+6*t+1))
    return a, b, c


def graph_for(a, b, c, Nbox=None, tlimit=60):
    E = ec.triple_curve(a, b, c)
    alarm(tlimit)
    try:
        r, R, gens, tpts = ec.mw_basis(E)
    finally:
        cancel_alarm()
    rank = len(gens)
    N = Nbox if Nbox is not None else {1: 24, 2: 8, 3: 4, 4: 3}.get(rank, 2)
    ex = ec.extensions(a, b, c, E=E, N=N, gens=gens, tpts=tpts)
    ds = sorted(ex, key=height)
    abc = a * b * c
    # structural partner sets: d' = x(T +- S')/abc
    adj = {d: set() for d in ds}
    edges = []
    for x, y in itertools.combinations(ds, 2):
        if ok(x, y):
            adj[x].add(y); adj[y].add(x)
            edges.append((x, y))
    # structural edges: triangles; an edge is structural if x,y share a triangle, i.e. both
    # adjacent to a common third vertex forming a triangle that is an S'-orbit.  Simpler:
    # count triangles; for DKMS triples each vertex should be in exactly one triangle.
    rst = qsqrt((a*b+1)*(a*c+1)*(b*c+1))
    Sp = [P(mpq(1)), P(rst)]
    def partners(x):
        X = x * abc
        Y2 = (X + a*b) * (X + a*c) * (X + b*c)
        Y = qsqrt(Y2)
        outp = set()
        for sy in (Y, -Y):
            T = [P(X), P(sy)]
            for sg in (Sp, pari.ellneg(E, Sp)):
                U = pari.elladd(E, T, sg)
                if len(U) > 1:
                    outp.add(M(U[0]) / abc)
        return outp
    nonstruct = []
    for x, y in edges:
        if y not in partners(x):
            nonstruct.append((x, y))
    four = []
    for x in ds:
        for y in adj[x]:
            if y <= x:
                continue
            for z in adj[x] & adj[y]:
                if z <= y:
                    continue
                for w in adj[x] & adj[y] & adj[z]:
                    if w <= z:
                        continue
                    four.append((x, y, z, w))
    deg = {}
    for d in ds:
        deg[len(adj[d])] = deg.get(len(adj[d]), 0) + 1
    zeros = sum(1 for d in ds for s in (a, b, c) if d * s + 1 == 0)
    return {"rank": rank, "ub": R, "N": N, "npts": len(ds), "nedges": len(edges),
            "degree_hist": deg, "nonstruct": [[str(x), str(y)] for x, y in nonstruct],
            "four": [[str(v) for v in q] for q in four], "zeros": zeros}


if __name__ == "__main__":
    outp, B, wi, nw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    ts = []
    for q in range(1, B + 1):
        for p in range(1, 4 * B + 1):
            if gcd(p, q) == 1 and mpq(p, q) != 1:
                ts.append(mpq(p, q))
    ts.sort(key=height)
    fo = open(outp, "a")
    for t in ts[wi::nw]:
        try:
            a, b, c = dkms_triple(t)
        except ZeroDivisionError:
            continue
        if not is_tuple([a, b, c]):
            continue
        t0 = time.time()
        try:
            res = graph_for(a, b, c)
        except AlarmInterrupt:
            print("timeout", t, flush=True)
            continue
        except Exception as e:
            print("err", t, repr(e), flush=True)
            continue
        res.update({"t": str(t), "triple": [str(a), str(b), str(c)], "sec": round(time.time() - t0, 1)})
        fo.write(json.dumps(res) + "\n"); fo.flush()
        flag = "!!!! FOUR-CLIQUE" if res["four"] else ""
        print(f"t={t} rank={res['rank']}/{res['ub']} pts={res['npts']} edges={res['nedges']} nonstruct={len(res['nonstruct'])} deg={res['degree_hist']} {res['sec']}s {flag}", flush=True)
