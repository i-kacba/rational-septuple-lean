"""Real and p-adic certificates for the strict C=0 surface at r=-2, x=0."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
from argparse import ArgumentParser
from collections import Counter

import sympy as S
from cypari2 import Pari

from superpositions_closure import (
    closure_data, decode_points, esym, fibres, norm_factors, r5quad, u, z,
)
from superpositions import add, canonical, inspect
from superpositions_genus import analyze, fibre
from superpositions_kummer import XYZ, branches, relation_pivots
from superpositions_strict_weak import boundary_polynomial
from superpositions_weak import jacobian


ROW=(('P',0,(1,2),((3,4),(5,6))),('4',(0,3,4,5)),('5',(0,1,2,3,6)))
RELATIONS=(('4',(0,1,3,6)),('5',(0,2,4,5,6)))
P,Q=Fraction(3),Fraction(-5,9)
SMALL_PRIMES=[(5,'-3/2',2,58896278789108),(7,'-3',0,1048090412427861),
              (11,'2',0,28681195042592457938),(13,'-3/2',0,981262009799865984724),
              (17,'-1/3',0,2387782766129059677525407),(19,'-1/2',0,3705336840943952656398275),
              (23,'-2',0,873353004204653244366051036),(29,'-3',0,151515031801334656942566756259),
              (31,'-2',0,69422679350591421637763237459),
              (37,'-2',0,10903236090495242155493664992411),
              (41,'-2',0,45618499604514568962209776322573)]


class Interval:
    """Closed interval over rational endpoints, with outward square roots."""

    def __init__(self, lo, hi=None):
        self.lo=Fraction(lo)
        self.hi=self.lo if hi is None else Fraction(hi)
        assert self.lo<=self.hi

    @staticmethod
    def coerce(x):
        return x if isinstance(x,Interval) else Interval(x)

    def __bool__(self):
        return self.lo>0 or self.hi<0

    def __add__(self,x):
        x=self.coerce(x)
        return Interval(self.lo+x.lo,self.hi+x.hi)

    __radd__=__add__

    def __sub__(self,x):
        x=self.coerce(x)
        return Interval(self.lo-x.hi,self.hi-x.lo)

    def __rsub__(self,x):
        return self.coerce(x)-self

    def __mul__(self,x):
        x=self.coerce(x)
        products=[a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return Interval(min(products),max(products))

    __rmul__=__mul__

    def __truediv__(self,x):
        x=self.coerce(x)
        assert x
        return self*Interval(1/x.hi,1/x.lo)

    def __rtruediv__(self,x):
        return self.coerce(x)/self

    def sqrt(self):
        assert self.lo>0
        scale=2**100
        floor=lambda x:isqrt(x.numerator*scale**2//x.denominator)
        return Interval(Fraction(floor(self.lo),scale),Fraction(floor(self.hi)+1,scale))


def board(a,r=Fraction(-2)):
    b=(r*r-1)/a
    c=a+b+2*r
    d=(2*r-1)/((r-1)**2*c)
    return a,b,c,d


def decode(a,is_square,r=Fraction(-2)):
    core=board(a,r)
    radicands=[1+x*y for x,y in combinations(core,2)]
    assert all(map(is_square,radicands))
    m=prod(core)
    linear=sum(core)*(1+m)+2*esym(core,3)
    delta=2*prod(t.sqrt() for t in radicands)
    denom=(m-1)*(m-1)
    e,f=((linear+s*delta)/denom for s in (-1,1))
    a,b,c,d=core
    vals=(0,e,f,a,b,c,d)
    assert all(vals[1:]) and all(x-y for x,y in combinations(vals,2))
    assert all(is_square(1+x*y) for x,y in combinations(vals,2))
    assert a*d*e*f-1
    return vals


def rank(rows):
    rows=[r[:] for r in rows]
    done=0
    for j in range(7):
        pivot=next((i for i in range(done,len(rows)) if rows[i][j]),None)
        if pivot is None:
            continue
        rows[done],rows[pivot]=rows[pivot],rows[done]
        row=rows[done]
        for i in range(done+1,len(rows)):
            mul=rows[i][j]/row[j]
            rows[i]=[0]*(j+1)+[rows[i][k]-mul*row[k] for k in range(j+1,7)]
        done+=1
    return done


def assert_smooth(vals):
    J=jacobian(vals,ROW)
    fix_ab=[0,0,0,vals[4],vals[3],0,0]
    dx=[1,0,0,0,0,0,0]
    ranks=(rank(J),rank(J+[fix_ab]),rank(J+[fix_ab,dx]))
    assert ranks==(5,6,7),ranks
    return ranks


def polynomial(parameter=-2):
    a,r,F=boundary_polynomial()
    return S.Poly(F.subs(r,parameter),a).clear_denoms()[1].primitive()[1]


def exact_model(par,g,A,r=Fraction(-2)):
    a,b,c,d=board(par.Mod(A,g),r)
    leading,linear,constant=r5quad((a,b,c,d),1)
    ef_sum=-linear/leading
    ef_product=constant/leading
    assert (a+d-ef_sum)**2-4*(1+a*d)*(ef_product+1)==0
    assert (a+b-c)**2-4*(1+a*b)==0


def padic_control(par,g,A,p,k,b0,r=Fraction(-2)):
    scale=par(p)**k
    H=g.subst(A,scale*A)
    H/=par(p)**min(c.valuation(p) for c in H.Vecrev() if c)
    v=int(H.subst(A,b0).valuation(p))
    d=int(H.deriv(A).subst(A,b0).valuation(p))
    assert v>2*d and d>=0
    # Hensel gives an exact root in this entire ball.
    b=b0+par(f'O({p}^{v-d})')
    def is_square(x):
        if isinstance(x,int):
            return x==1
        return bool(x and x.padicprec(p)>x.valuation(p)+(2 if p==2 else 0) and x.issquare())
    vals=decode(scale*b,is_square,r)
    print(p,'r',r,'scaled centre',b0,'scale',scale,'Hensel (v,d)',(v,d),
          'ranks',assert_smooth(vals),flush=True)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--model',action='store_true')
    parser.add_argument('--genus',action='store_true')
    parser.add_argument('--small-primes',action='store_true')
    parser.add_argument('--height',type=int)
    args=parser.parse_args()
    F=polynomial()
    par=Pari()
    A=par('strict_local_a')
    g=par.Pol(list(map(int,F.all_coeffs())),A)
    assert par.polisirreducible(g)
    exact_model(par,g,A)
    print('r = -2, primitive boundary quintic',F.as_expr())
    lo=Fraction(3305515934438176311708,10**22)
    hi=Fraction(3305515934438176311709,10**22)
    assert F.eval(lo)*F.eval(hi)<0
    vals=decode(Interval(lo,hi),lambda x:Interval.coerce(x).lo>0)
    print('real bracket',lo,hi,'ranks',assert_smooth(vals))
    padic_control(par,g,A,2,-2,174469950579)
    padic_control(par,g,A,3,2,84672201606778579)
    if args.small_primes:
        for p,r,k,b0 in SMALL_PRIMES:
            r=Fraction(r)
            f=par.Pol(list(map(int,polynomial(r).all_coeffs())),A)
            exact_model(par,f,A,r)
            padic_control(par,f,A,p,k,b0,r)
    if args.model or args.height or args.genus:
        h=build_model(par,g,A)
        if args.genus:
            analyze(h)
            rooted_genus(h)
        if args.height:
            counts=Counter()
            for U,Zs in fibres(h,args.height):
                counts['fibres']+=1
                if Zs is None:
                    counts['sieve rejects']+=1
                    continue
                for Z in Zs:
                    counts['quotient points']+=1
                    for _ in decode_points(P,Q,RELATIONS,U,Z):
                        counts['ordinary decodes']+=1
            print(dict(counts),flush=True)


def build_model(par,g,A):
    a,b,c,_=board(par.Mod(A,g))
    U0,Z0=a*c,a*a
    board_pol,R,L,N=closure_data(P,Q,RELATIONS)
    # Both completion equations are invariant under exchange of the two fifths.
    assert not R.nth(1) and not L.nth(1) and not N.nth(1)

    def specialize(h):
        num,den=S.cancel(h).as_numer_denom()
        def evaluate(poly):
            return sum(par(str(c))*U0**i*Z0**j for (i,j),c in S.Poly(poly,u,z).terms())
        return evaluate(num)/evaluate(den)

    candidates=[h for h,m in norm_factors(board_pol,R) if not specialize(h)]
    assert len(candidates)==1
    h=candidates[0]
    assert specialize(h.diff(z)) and specialize(L.nth(0)) and not specialize(N.nth(0))
    print('strict quotient bidegree',S.degree(h,u),S.degree(h,z),flush=True)
    Path('closure_strict.txt').write_text(str(h)+'\n')
    return h


def rooted_genus(F):
    P0,Q0=map(S.Rational,(P,Q))
    M=P0*Q0
    pivots=relation_pivots(RELATIONS)
    assert inspect(ROW)[:3]==(2,0,0) and len(pivots)==21
    add(pivots,XYZ)
    assert len(pivots)==22
    print('Strict orbit',canonical(ROW),'all edge roots forced after decoding a,e,f',flush=True)

    Fz=F.diff(z)
    coefficients=S.Poly(F,z)
    assert S.factor_list(coefficients.LC(),u)[1]==[(9*u+5,8)]
    factors=S.factor_list(coefficients.nth(0),u)[1]
    simple=[g for g,n in factors if g!=u and n==1]
    assert len(factors)==4 and S.degree(F,u)==S.total_degree(F)==20
    assert dict(factors)[u]==8 and sum(S.degree(g,u) for g in simple)==12
    assert all(F.subs({u:s,z:0}) for s in (-1,-M,Q0))
    assert branches(F,-1)==Counter({2:6}) and branches(F,-M)==Counter({1:12})
    for ratio in (-1/Q0,-P0):
        contact=F.subs(z,ratio*u)
        factors=S.factor_list(contact,u)[1]
        assert len(factors)==2 and dict(factors)[u]==8
        g=next(f for f,n in factors if n==2)
        assert S.degree(g,u)==6 and S.gcd(g,Fz.subs(z,ratio*u))==1
        assert all(contact.subs(u,s) for s in (-1,-M,Q0))
        assert S.gcd(g,coefficients.LC())==1
        assert S.degree(contact,u)==S.total_degree(F)
        lowest=min(S.Poly(F.subs(z,u*z),u).terms())[1]
        assert lowest.subs(z,ratio)!=0

    zero=fibre(F,12,0)
    assert all(e==2 and track[0] in ('0','1','9') for _,e,_,track in zero)
    assert all(track[1:3]==('1','-27/5') for *_,track in zero if track[0]=='0')
    inf=fibre(F,12,'infty')
    assert all(e%2==0 and track[:2]==('pole','1') for _,e,_,track in inf)
    poles=[t for t in fibre(F,12,Q0) if t[3][0]=='pole']
    assert len(poles)==4 and all(e==1 and track[1]=='2' for _,e,_,track in poles)
    print('strict supports: z has 12 odd zeros; cross product has those 12 plus 12 above u=5/3',flush=True)
    print('strict rooted degree 4, full geometric genus',1+4*(9-1)+24,flush=True)


if __name__=='__main__':
    main()
