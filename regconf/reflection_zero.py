"""Fixed-anchor quotient search for reflection with a product-minus-one orbit."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd

from cypari2 import Pari

from cross_search import square


def gate(x):
    return square(2*(1+x*x))


def height_ratios(bound):
    for den in range(1,bound+1):
        for num in range(den+1,bound+1):
            if gcd(num,den)==1:
                yield F(num,den)


def ordinary_label(a,u):
    return u>0 and u not in (F(1),1/a) and a*u*u!=1


def quotient_scales(pari,scales):
    var=pari('x')
    poly=pari(1)
    for m in scales:
        poly*=m.denominator**2+m.numerator**2*var**2
    return poly


def abscissae(pari, poly, bound):
    return sorted({abs(F(str(row[0]))) for row in pari.hyperellratpoints(poly,bound)})


def physical(a,u):
    return (a*a*u*u-1)/(a*(1+u*u))


def verify(a,u,v):
    labels=(F(1),u,1/(a*u),v,1/(a*v))
    xs=(a,-1/a,*(physical(a,x) for x in labels))
    if len(set(xs))==7 and 0 not in xs and all(square(1+x*y) for x,y in combinations(xs,2)):
        print('SEPTUPLE', xs, flush=True)


def search(abound,ubound,vbound):
    pari=Pari()
    stats=Counter()
    for a in height_ratios(abound):
        if not gate(a):
            continue
        stats['anchor_fibres']+=1
        for u in abscissae(pari,quotient_scales(pari,[F(1),a]),ubound):
            if not ordinary_label(a,u):
                continue
            stats['ordinary_pair_quotient_abscissae']+=1
            if not gate(u) or not gate(a*u):
                continue
            stats['first_reflected_pair']+=1
            poly=quotient_scales(pari,[F(1),a,a*u,1/u])
            for v in abscissae(pari,poly,vbound):
                if not ordinary_label(a,v) or v in (u,1/(a*u)):
                    continue
                stats['second_pair_quotient_abscissae']+=1
                if all(gate(x) for x in (v,a*v,a*u*v,u/v)):
                    verify(a,u,v)
    print(dict(stats),flush=True)


if __name__=='__main__':
    arg=ArgumentParser(description=__doc__)
    arg.add_argument('a',type=int)
    arg.add_argument('u',type=int)
    arg.add_argument('v',type=int)
    opt=arg.parse_args()
    search(opt.a,opt.u,opt.v)
