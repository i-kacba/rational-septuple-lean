"""Rank obstructions for a regular fourth cosine on moving rectangle triangles."""
import argparse
import json
from collections import Counter
from pathlib import Path
from itertools import combinations
from mw_search import Q, p, sq, sqrtq


def quartic_group(b, c, d):
    # y²=x⁴+bx³+cx²+dx+1 has rational points at infinity.
    I=12-3*b*d+c*c
    J=72*c+9*b*c*d-27*d*d-27*b*b-2*c**3
    E=p.ellinit([0,0,0,p(str(-27*I)),p(str(-27*J))])
    rank=list(map(int,p.ellrank(E)[:2]))
    return rank,int(p.elltors(E)[0])


def analyse(t):
    mu=2/(1-t)
    S,ns=quartic_group(0,2-4*mu**2,0)
    H,nh=quartic_group(2*mu,2,-2*mu)
    # Four points above {0,infinity}. At any other viable S point the
    # parameter orbit {u,-u,1/u,-1/u} has size four with two signs.
    # Its numerator cannot vanish rationally unless 1-(1/mu)^2 is square.
    # Do not exclude zero ordinates of S by point-count alone: d=±1 is
    # already a discarded endpoint. Rank zero with ns<12 suffices.
    return dict(t=str(t),S=S,H=H,torsS=ns,torsH=nh,
                excluded=(S[1]==0 and ns<12) or (H[1]==0 and nh==8))


def signed_factors(t):
    # Four linear square tests on z=d². Each of the five elliptic
    # character quotients is split over Q, with explicit abscissa map.
    h=(1-t)/2
    j=(1+t)/2
    x=p('x')
    ps=p(str(h*h))
    qs=p(str(j*j))
    factors=[x,1-x,1-ps*x,1-qs*x]
    ranks=[]
    excluded=False
    for ids in [*combinations(range(4),3),(0,1,2,3)]:
        invert=len(ids)==4
        f=(x-1)*(x-ps)*(x-qs) if invert else factors[ids[0]]*factors[ids[1]]*factors[ids[2]]
        A,B,C,D=[f.polcoef(i) for i in (3,2,1,0)]
        E=p.ellinit([0,B,0,A*C,A*A*D])
        rank=list(map(int,p.ellrank(E)[:2]))
        ranks.append(rank)
        if rank[1]>0:
            continue
        ts=p.elltors(E)
        points=[p('[0]')]
        for P,n in zip(ts[2],ts[1]):
            points=[p.elladd(E,Q0,p.ellmul(E,P,k)) for Q0 in points for k in range(int(n))]
        admissible=False
        for P in points:
            if len(P)!=2:
                continue
            z=Q(str(P[0]/A))
            if invert:
                if not z:
                    continue
                z=1/z
            if 0<z<1 and all(sq(y) for y in (z,1-z,1-h*h*z,1-j*j*z)):
                admissible=True
        if not admissible:
            excluded=True
    return ranks,excluded


def quotient(t, height):
    mu=2/(1-t)
    v=p('x')
    m=p(str(mu))
    F=(1+v*v)*(1+(1-m*m)*v*v)*(1-m*v+v*v)
    pts=p.hyperellratpoints(F*F.denominator()**2,height)
    arcs=set()
    for pt in pts:
        v=Q(str(pt[0]))
        if not v:
            continue
        if all(sq(h) for h in (1+v*v,1+(1-mu*mu)*v*v,1-mu*v+v*v)):
            arcs.add(v)
    quads=[]
    for v in arcs:
        c=1/sqrtq(1+v*v)
        d=mu*v*c
        discriminant=((1+t)*c)**2-4*t
        if not sq(discriminant):
            continue
        a=((1+t)*c+sqrtq(discriminant))/2
        b=t/a
        if len({abs(x) for x in (a,b,c,d)})!=4 or max(abs(x) for x in (a,b,c,d))>=1:
            continue
        if sq(1-a*a) and sq(1-b*b):
            quads.append(list(map(str,(a,b,c,d))))
    return sorted(map(str,arcs)),quads


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--height',type=int,default=0)
    args=parser.parse_args()
    small=Q(8700,8989)*Q(10504,12905)
    ts={small}
    if args.all:
        for row in Path(__file__).with_name('signedmw38.jsonl').read_text().splitlines():
            r=json.loads(row)
            if r.get('quads',0)>0:
                ts.add(Q(r['t']))
    totals=Counter()
    for pos in sorted(ts,key=lambda t:t.denominator):
        ranks,excluded=signed_factors(pos)
        totals['signed_fibres']+=1
        totals['signed_excluded']+=excluded
        for t in [pos,-pos]:
            row=analyse(t)
            row.update(signed_ranks=ranks,signed_excluded=excluded)
            if args.height and not row['excluded']:
                arcs,quads=quotient(t,args.height)
                row.update(arcs=arcs,quads=quads)
                totals['arcs']+=len(arcs)
                totals['quads']+=len(quads)
            totals['fibres']+=1
            totals['excluded']+=row['excluded']
            print(json.dumps(row),flush=True)
    print(json.dumps(totals),flush=True)
