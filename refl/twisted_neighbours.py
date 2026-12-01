"""Search the strong graph 1-xy by gluing triangles from elliptic neighbour curves."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse
import json
from mw_search import Q, p, sq, sqrtq, small


def boost(x, h):
    return (x-h)/(1-h*x)


def projective_models(cosines):
    us = [sqrtq((1+x)/(1-x)) for x in cosines]
    for i, axis in enumerate(us):
        t = -cosines[i]
        k = 2*axis/(1+axis*axis)
        tau = t/k
        rest = [x for j,x in enumerate(cosines) if i != j]
        xs = [(t+x)/k for x in rest]
        vals = [tau,*xs,*((tau-x)/(1+tau*x) for x in xs)]
        count = sum(sq(1+t*(x+y)+x*y) for x,y in combinations(rest,2))
        if len(set(vals)) == 7 and all(vals):
            score = sum(sq(1+x*y) for x,y in combinations(vals,2))
            yield count,score,vals


class Graph:
    def __init__(self):
        self.edges = defaultdict(set)
        self.triples = set()
        self.quads = set()

    def add_edge(self, x, y):
        if y in self.edges[x]:
            return
        self.edges[x].add(y)
        self.edges[y].add(x)
        for z in self.edges[x]&self.edges[y]:
            self.triples.add(tuple(sorted((x,y,z))))
            for t in self.edges[x]&self.edges[y]&self.edges[z]:
                quad = tuple(sorted((x,y,z,t)))
                if quad in self.quads:
                    continue
                assert all(v and abs(v)<1 and sq(1-v*v) for v in quad)
                assert all(sq(1-a*b) for a,b in combinations(quad,2))
                self.quads.add(quad)
                print(json.dumps(dict(quad=list(map(str,quad)),models=[
                    [a,b,list(map(str,vs))] for a,b,vs in projective_models(quad)])),flush=True)

    def seed(self, tri):
        for h in (0,*tri):
            orbit = [boost(x,h) for x in (0,*tri) if x != h]
            for sign in (1,-1):
                for a,b in combinations(orbit,2):
                    self.add_edge(sign*a,sign*b)


def finite_combinations(E, basis, bound):
    n = len(basis)
    b = bound if n < 3 else min(bound,4 if n==3 else 2)
    multiples = [[p.ellmul(E,P,i) for i in range(-b,b+1)] for P in basis]
    for coeff in product(range(-b,b+1),repeat=n):
        if next((j for j in coeff if j),0)<0:
            continue
        R = p("[0]")
        for row,j in zip(multiples,coeff):
            R = p.elladd(E,R,row[j+b])
        yield R


def fibre(a, bound, bits):
    A = p(str(a))
    E = p.ellinit([0,-1,0,-A*A,A*A])
    basis = list(p.ellrank(E)[3])
    tors = p.elltors(E)
    ts = [p("[0]")]
    for t,n in zip(tors[2],tors[1]):
        ts = [p.elladd(E,P,p.ellmul(E,t,j)) for P in ts for j in range(int(n))]
    xs = set()
    for P in finite_combinations(E,basis,bound):
        if len(P)==2 and max(int(P[0].numerator()).bit_length(),int(P[0].denominator()).bit_length())>bits+30:
            continue
        for T in ts:
            R = p.elladd(E,P,T)
            if len(R)!=2:
                continue
            x = Q(str(R[0]))/a
            if not x or x==a or abs(x)>=1 or not small(x,bits) or not sq(1-a*x):
                continue
            assert sq(1-x*x)
            xs.add(x)
    return xs


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--axes", type=int, default=150)
    parser.add_argument("--bound", type=int, default=10)
    parser.add_argument("--bits", type=int, default=190)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    root=Path(__file__).parent
    rows=[json.loads(line) for file in ("mw_35.jsonl","mw_105.jsonl")
          for line in (root/file).read_text().splitlines()]
    rows = [r for r in rows if r["kind"]=="curve" and r.get("single",0)>0]
    rows.sort(key=lambda r:(-r["single"], Q(r["f"]).denominator))
    graph = Graph()
    nc,nt,ne = 0,0,0
    for r in rows[:args.axes]:
        f=Q(r["f"])
        a=2*f/(1+f*f)
        xs=fibre(a,args.bound,args.bits)
        nc += len(xs)
        for x in xs:
            graph.add_edge(a,x)
            graph.add_edge(-a,-x)
        for x,y in combinations(xs,2):
            ne += 1
            if sq(1-x*y):
                nt += 1
                graph.seed((a,x,y))
    if args.out:
        args.out.write_text("".join(json.dumps(list(map(str,tri)))+"\n" for tri in sorted(graph.triples)))
    print(json.dumps(dict(axes=min(len(rows),args.axes),neighbours=nc,candidate_edges=ne,
                          seed_triangles=nt,triangles=len(graph.triples),quads=len(graph.quads))),flush=True)


if __name__=="__main__":
    main()
