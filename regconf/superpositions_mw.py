"""Search fixed fibres via the elliptic curve of the first rooted cross product."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from cypari2 import Pari

from superpositions_closure import CLOSURES, controls, decode_points, fibre_evaluator, sqrtq
from superpositions_kummer import Fpoly
from superpositions_strict_local import P as STRICT_AD, Q as STRICT_BC, RELATIONS


def search(variant, span):
    if variant=='strict':
        PP,QQ,relations=STRICT_AD,STRICT_BC,RELATIONS
    else:
        i=0 if variant=='I' else 1
        PP,QQ,*_=controls(i)
        relations=CLOSURES[i]
    M=PP*QQ
    par=Pari()
    E=par.ellinit([0,str(1+M),0,str(M),0])
    rank=par.ellrank(E);tors=par.elltors(E)
    print('ellrank',rank[:2],'reported points',rank[3],flush=True)
    O=par('[0]')
    TS=[]
    for case in product(*(range(int(k)) for k in tors[1])):
        P=O
        for num,B in zip(case,tors[2]):
            P=par.elladd(E,P,par.ellmul(E,B,num))
        TS.append(P)
    steps=[list(par.ellmul(E,b,h) for h in range(-span,span+1)) for b in rank[3]]
    seen=set(); stats=Counter()
    evaluate=fibre_evaluator(Fpoly(variant))
    for J in product(*steps):
        S=O
        for j in J:S=par.elladd(E,S,j)
        for T in TS:
            P=par.elladd(E,S,T)
            if len(P)==1:continue
            U=Q(str(P[0]))
            if U in seen:continue
            seen.add(U);stats['unique u']+=1
            if U in (0,-1,-M) or sqrtq(1+U) is None or sqrtq(1+M/U) is None:
                continue
            stats['individual roots']+=1
            points=evaluate(U)
            if points is None:continue
            stats['passed sieve']+=1
            for Z in points:
                stats['rational quotient points']+=1
                print('MW candidate',U,Z,flush=True)
                for _ in decode_points(PP,QQ,relations,U,Z):stats['ordinary decodes']+=1
    print(variant,'box',span,dict(stats),flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('variant',choices=('I','II','strict'))
    parser.add_argument('span',type=int)
    args=parser.parse_args()
    search(args.variant,args.span)
