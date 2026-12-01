"""Generate signed first-stage points by two-descent and test all four matchings."""
import argparse
import json
from collections import Counter
from functools import partial
from itertools import combinations,product
from math import gcd
from mw_search import Q, sq, sqrtq, certify
from signed_mw import gen


def signed_output(a,b,c):
    j=1+a*b+a*c+b*c
    if not sq(j) or not j: return None
    g=(1-a*a)*(1-b*b)*(1-c*c)
    if not g or not sq(g): return None
    P=sqrtq(g)
    n=a+b+c+a*b*c
    plus=[]; mates=[]
    for x,y,z in ((a,b,c),(b,a,c),(c,a,b)):
        if not 1+y*z: return None
        plus.append((1-x*x)*(y+z)/P)
        mates.append(x*(1-y*y)*(1-z*z)/(P*(1+y*z)))
    vals=[n/P,*plus,*mates]
    if 0 in vals or len(set(vals))!=7: return None
    assert not certify(vals)
    return list(map(str,vals))


def point(t,a,b,stats):
    assert sq(1+t) and sq(1-t) and t==a*b
    d=2*sqrtq((1-a*a)*(1-b*b))/(1-t*t)
    assert all(sq(1+i*d) for i in (a,-a,b,-b))
    S=1-d*d
    stats['positive_d_under_one']+=d<1
    hs=[]
    for sign_b,sign_d in product([1,-1],repeat=2):
        c=(a+sign_b*b)/(1+sign_b*t)
        H=1-sign_d*c*d
        if sq(H):
            hs.append((sign_b,sign_d,str(H)))
            if sq(S):
                out=signed_output(a,sign_b*b,-sign_d*d)
                if out: print(json.dumps(dict(septuple=out)),flush=True)
    stats['pairs']+=1
    stats['S']+=sq(S)
    stats['some_H']+=bool(hs)
    stats['S_and_some_H']+=bool(hs) and sq(S)
    if hs or sq(S):
        print(json.dumps(dict(kind='residual',t=str(t),a=str(a),b=str(b),d=str(d),S=str(S),H=hs)),flush=True)


def run(H,depth,bits,shard,shards,previous=0):
    ts=set(); prior=set()
    for n in range(2,H+1):
        for i in range(1,n):
            if gcd(i,n)==1:
                u=Q(i,n);t=4*u*(1-u*u)/(1+u*u)**2;ts.add(t)
                if n<=previous:prior.add(t)
    stats=Counter()
    for t in sorted(ts-prior,key=lambda x:(x.denominator,x.numerator))[shard::shards]:
        pairs,rank,ngen=gen(t,depth,bits)
        stats['fibres']+=1;stats['populated']+=bool(pairs)
        for a,b in sorted(pairs):
            point(t,a,b,stats)
        if pairs:
            first=min(pairs,key=lambda ab:max(q.denominator.bit_length() for q in ab))
            print(json.dumps(dict(kind='fibre',t=str(t),rank=rank,n=len(pairs),seed=list(map(str,first)))),flush=True)
        if stats['fibres']%25==0: print(json.dumps(dict(kind='checkpoint',**stats)),flush=True)
    print(json.dumps(dict(kind='total',**stats)),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('arguments',type=int,nargs=5);parser.add_argument('--previous',type=int,default=0)
    args=parser.parse_args();run(*args.arguments,previous=args.previous)
