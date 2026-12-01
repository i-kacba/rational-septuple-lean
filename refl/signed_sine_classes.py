"""Search the three-sine condition via two quadratic twists of the j=1728 curve."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import isqrt
from mw_search import Q,p,sq,small
from twisted_neighbours import finite_combinations


def sines(D,bound,bits):
    E=p.ellinit([0,0,0,-D*D,0])
    rank=p.ellrank(E)
    basis=list(rank[3])
    if not basis:
        return set()
    tors=[p('[0]'),p([0,0]),p([D,0]),p([-D,0])]
    result=set()
    for P in finite_combinations(E,basis,bound):
        for T in tors:
            R=p.elladd(E,P,T)
            if len(R)!=2:
                continue
            X=Q(str(R[0]))
            if -D<X<0 and small(X,bits) and sq(-X):
                x=-X/D
                assert sq(1-x*x)
                result.add(x)
    return result


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--max-class',type=int,default=1000)
    parser.add_argument('--depth',type=int,default=9)
    parser.add_argument('--bits',type=int,default=450)
    args=parser.parse_args()
    stats=Counter()
    for D in range(1,args.max_class+1):
        if any(D%(j*j)==0 for j in range(2,isqrt(D)+1)):
            continue
        stats['squarefree_classes']+=1
        xs=sines(D,args.depth,args.bits)
        stats['sines']+=len(xs)
        for x,y in combinations(xs,2):
            stats['pairs']+=1
            d=x+y
            if d>=1 or not sq(2*D*d):
                continue
            stats['mean_square']+=1
            if sq(1-d*d):
                stats['triples']+=1
                print('hit',D,x,y,d,flush=True)
    print(dict(stats),flush=True)
