from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from cypari2 import Pari
import sys

from census import check, is_sq
from extras import p148

P=Pari()
MINIMAL=P('E->{my(v); [ellminimalmodel(E,&v),v]}')


def f(q):
    return F(str(q))


def t_points(w, height):
    t=(4*w+3)/(2*(1-w*w))
    if t in (0,F(1,2),F(2,3),1,F(3,2),2):
        return []
    H=2*t*t-3*t+2
    B0=H*(2*t-1)/t
    beta=(2-t)/2
    assert is_sq(H/2)
    residuals=[(beta,1+(t-2)*H/(2*t)),(1-H*(2*t-1)/(2*t*t),H*H*(2*t-1)/(2*t**3))]
    out=[]
    for i,(a,b) in enumerate(residuals):
        E0=P.ellinit([0,str(a*B0+b),0,str(a*b*B0),0])
        E,coord=MINIMAL(E0)
        rank=P.ellrank(E)
        ts=P.elltors(E)
        tors=[P([0])]
        for g,o in zip(ts[2],ts[1]):
            tors=[P.elladd(E,t,P.ellmul(E,g,j)) for t in tors for j in range(int(o))]
        points=list(P.ellratpoints(E,height))+tors
        generators=list(rank[3])
        generators=[P.ellmul(E,g,n) for g in generators for n in range(1,4)]+[P.elladd(E,g,P.ellmul(E,h,n)) for g,h in combinations(generators,2) for n in (-1,1)]
        points.extend(P.elladd(E,g,T) for g,T in product(generators,tors))
        Xs={f(P.ellchangepointinv(pt,coord)[0])/a for pt in points if len(pt)==2}
        for X in Xs:
            if X<=0 or not is_sq(X) or not is_sq((H+(2-t)*X)/2) or not is_sq(X+B0) or not is_sq(a*X+b):
                continue
            K=F(isqrt(X.numerator),isqrt(X.denominator))
            vals=p148(w,K)
            if not all(vals) or len(set(vals))!=7:
                continue
            fails=check(vals)
            assert len(fails)<=1
            print('return',w,t,K,'fails',fails,'entries', *vals,flush=True)
        out.append((i,tuple(int(n) for n in rank[:2]),len(Xs)))
    return out


if __name__=='__main__':
    S=[F(x) for x in sys.argv[1:]] or [F(x) for x in ('-24/25','8/5','5/2','2/5','6/5','5/6','7/3','7/4','7/5','3/7','4/7','5/7','-2/5','1/5','-1/5','1/6','-1/6','8/9','-8/9','5/9','-5/9')]
    for w in S:
        print('fibres',w,t_points(w,30000),flush=True)
