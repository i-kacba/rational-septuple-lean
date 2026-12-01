"""Order-four reflected orbit construction and a bounded genus-one orbit search."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

from cypari2 import Pari

from cross_search import square


def root(x):
    assert square(x), x
    return F(isqrt(x.numerator),isqrt(x.denominator))


def base(t):
    tau=2*t/(1-t*t)
    w=root(2-t*t)
    assert square(2*(1+t*t)), t
    u=1/w
    return tau,(t+u)/(1-t*u),(t-u)/(1+t*u)


def data(pari, t):
    a,b,c=base(t)
    h=a*b*c
    A=a*b+a*c+b*c
    B=h*(a+b+c)
    curve=pari.ellinit([0,str(A),0,str(B),str(h*h)])
    Sy=root(1+A+B+h*h)
    S=pari(f'[1,{Sy}]')
    assert all(square(1+x*y) for x,y in combinations((a,b,c),2))
    assert pari.ellmul(curve,S,2)==pari(f'[{ -b*c },0]')
    return (a,b,c),h,A,B,curve,S


def disjoint_branch_zeros(a,h,A,B,S):
    f=lambda U: U**3+A*U**2+B*U+h*h
    ys=F(str(S[1]))
    s=root(1+a*a)
    UU=[h*(a-s),h*(a+s)]
    for U in UU:
        assert U!=1 and f(U)!=0
        for V in UU:
            Y=(f(U)+ys*ys-(U+1+A+V)*(U-1)**2)/(2*ys)
            if Y*Y==f(U):
                return False
    return True


def search(t, bound):
    pari=Pari()
    abc,h,A,B,E,S=data(pari,t)
    print('BASE', t, abc, 'diagonal branch zeros disjoint', disjoint_branch_zeros(abc[0],h,A,B,S))
    rank=pari.ellrank(E)
    tors=pari.elltors(E)
    print('group',rank[:2],tors[:2])
    if not len(rank[3]):
        return
    first=rank[3][0]
    T=tors[2][0]
    P0=pari(f'[0,{h}]')
    stats=Counter()
    visited=set()
    for n in range(-bound,bound+1):
        part=pari.elladd(E,P0,pari.ellmul(E,first,2*n))
        for j in range(4):
            P=pari.elladd(E,part,pari.ellmul(E,T,2*j))
            points=[pari.elladd(E,P,pari.ellmul(E,S,k)) for k in range(4)]
            if any(len(Q)==1 for Q in points):
                continue
            orbit=tuple(F(str(Q[0]))/h for Q in points)
            xs=(*abc,*orbit)
            if len(set(xs))!=7 or 0 in xs:
                continue
            key=frozenset(xs)
            if key in visited:
                continue
            visited.add(key)
            tau=abc[0]
            assert all((tau-orbit[k])/(1+tau*orbit[k])==orbit[k+2] for k in (0,1))
            bad=[(i,j) for i,j in combinations(range(7),2) if not square(1+xs[i]*xs[j])]
            assert set(bad)<={(3,5),(4,6)}
            stats[21-len(bad)]+=1
            if len(bad)<2:
                print('CANDIDATE', t, n, j, bad, xs,flush=True)
    print('SQUARE EDGES', dict(stats),flush=True)


if __name__=='__main__':
    for t in (F(7,17),F(4183,2993)):
        search(t,18)
