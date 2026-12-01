"""Extend a twisted triangle through its split cubic and the separate circle test."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
from mw_search import Q, p, sq, sqrtq, small
from twisted_neighbours import projective_models


def cubic(tri):
    a,b,c=tri
    h=a*b*c
    A,B,C= a*b,a*c,b*c
    E=p.ellinit([0,p(str(A+B+C)),0,p(str(A*B+A*C+B*C)),p(str(A*B*C))])
    def point(x):
        y=sqrtq((1-a*x)*(1-b*x)*(1-c*x))
        return p([p(str(-h*x)),p(str(h*y))])
    return E,h,point


def coefficients(n, left):
    if n==0:
        yield ()
        return
    for j in range(-left,left+1):
        for tail in coefficients(n-1,left-abs(j)):
            yield (j,*tail)


def run(tri, depth, bits, ranked):
    E,h,point=cubic(tri)
    O=p("[0]")
    anchor=point(Q(0))
    marked=[point(x) for x in tri]
    gens=[p.ellmul(E,anchor,2),*(p.ellsub(E,P,anchor) for P in marked)]
    if sq((1-tri[0])*(1-tri[1])*(1-tri[2])):
        gens.append(p.ellsub(E,point(Q(1)),point(Q(-1))))
    shifts=[O]
    if ranked:
        rank=p.ellrank(E,0,p([anchor,*marked]))
        gens=[p.ellmul(E,P,2) for P in rank[3]]
        ts=p.elltors(E)
        for T,n in zip(ts[2],ts[1]):
            shifts=[p.elladd(E,V,p.ellmul(E,T,2*j)) for V in shifts for j in range(int(n))]
    gens=[P for P in gens if len(P)==2]
    rows=[[p.ellmul(E,T,j) for j in range(-depth,depth+1)] for T in gens]
    seen=set()
    for coeff in coefficients(len(rows),depth):
        R=anchor
        for row,j in zip(rows,coeff):
            if j:
                R=p.elladd(E,R,row[j+depth])
        for T in shifts:
            P=p.elladd(E,R,T)
            if len(P)!=2:
                continue
            x=-Q(str(P[0]))/h
            if x in seen or not x or x in tri or abs(x)>=1 or not small(x,bits):
                continue
            assert all(sq(1-x*y) for y in tri)
            seen.add(x)
    quads=[]
    for x in seen:
        if sq(1-x*x):
            q=tri+(x,)
            quads.append(q)
            print(json.dumps(dict(quad=list(map(str,q)),models=[
                [a,b,list(map(str,vs))] for a,b,vs in projective_models(q)])),flush=True)
    return len(seen),len(quads)


def quotient(tri,height):
    x=p("x")
    f=1-x*x
    for a in tri:
        f*=int(a.denominator)*(int(a.denominator)-int(a.numerator)*x)
    pts=p.hyperellratpoints(f,height)
    xs={Q(str(P[0])) for P in pts}
    hits=[z for z in xs if z and z not in tri and abs(z)<1 and sq(1-z*z)
          and all(sq(1-z*a) for a in tri)]
    for z in hits:
        print(json.dumps(dict(quad=list(map(str,tri+(z,))),via="genus two")),flush=True)
    return len(xs),len(hits)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--depth",type=int,default=5)
    parser.add_argument("--bits",type=int,default=400)
    parser.add_argument("--height",type=int,default=300000)
    parser.add_argument("--ranked",action="store_true")
    args=parser.parse_args()
    totals=Counter()
    with Path(__file__).with_name("twisted_triangles.jsonl").open() as f:
        for line in f:
            tri=tuple(Q(x) for x in json.loads(line))
            if sum(tri)<0:
                continue
            assert all(sq(1-x*y) for x,y in combinations(tri,2)) and all(sq(1-x*x) for x in tri)
            n,k=run(tri,args.depth,args.bits,args.ranked)
            h,j=quotient(tri,args.height)
            totals.update(triangles=1, neighbour_candidates=n, MW_quads=k, quotient_abscissas=h, quotient_quads=j)
    print(json.dumps(totals),flush=True)
