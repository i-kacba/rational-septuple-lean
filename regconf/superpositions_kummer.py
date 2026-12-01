"""Kummer root fields and ramification of the two fixed-product charts."""
from pathlib import Path
from collections import Counter

import sympy as S

from superpositions import add, atom, bit, square_rows
from superpositions_closure import CLOSURES, VARIANTS, u,z,controls
from superpositions_genus import fibre


XYZ=1<<21
CORE=('P',6,(4,5),((0,3),(1,2)))
def relation_pivots(closures):
    blocks4,blocks5,_,_=atom(CORE)
    blocks=blocks4|blocks5|{b for key,b in closures}
    pivots={}
    for b in blocks:
        for mask in square_rows(b):
            add(pivots,mask^XYZ)
    for pair in CORE[3]:
        add(pivots,bit(*pair))
    add(pivots,bit(4,5)^XYZ)
    return pivots


def parity(which):
    pivots=relation_pivots(CLOSURES[which])
    def mod(mask):
        while mask and mask.bit_length()-1 in pivots:
            mask^=pivots[mask.bit_length()-1]
        return mask
    if which==0:
        vars=[bit(0,1),bit(2,3)]
        assert mod(XYZ^vars[0])==0
    elif which==1:
        vars=[bit(0,1),bit(0,2),bit(2,6)]
        assert mod(XYZ^vars[0]^vars[1])==0
        # The extra edge remains outside the rooted core span at the level of the identities.
        assert mod(vars[-1]) not in [mod(q) for q in (0,vars[0],vars[1],vars[0]^vars[1])]
    else:
        vars=[bit(0,2),bit(1,3)]
        assert mod(XYZ^vars[0]^vars[1])==0
    assert 22-len(pivots)==len(vars)
    check=pivots.copy()
    for mask in vars:add(check,mask)
    assert len(check)==22
    return vars


def Fpoly(variant):
    return S.sympify(Path('closure_'+variant+'.txt').read_text().splitlines()[0],locals={'u':u,'z':z})


def branches(F,base):
    pts=Counter()
    for amount,e,known,path in fibre(F,int(S.degree(F,z)),base):
        assert known, (amount,e,path)
        pts[e]+=amount
    assert all(amount%e==0 for e,amount in pts.items())
    return Counter({e:amount//e for e,amount in pts.items()})


def odd(pts):
    return sum(n for e,n in pts.items() if e%2)


def ratio_projection(F):
    """Use z/u for the first coordinate and old u for the second."""
    terms=S.Poly(F,u,z).terms()
    low=min(a+b for (a,b),_ in terms)
    return sum(c*u**b*z**(a+b-low) for (a,b),c in terms)


def run():
    for i,variant in enumerate(VARIANTS):
        parity(i)
        F=Fpoly(variant)
        p,q,U0,Z0=map(S.Rational,controls(i))
        assert F.subs({u:U0,z:Z0})==0 and S.diff(F,z).subs({u:U0,z:Z0})!=0
        if variant=='H25':
            # Use z/u as the base variable. The two characters become
            # 1+Q(z/u) and 1+P/(z/u), with disjoint odd branch supports.
            G=ratio_projection(F)
            places=[branches(G,base) for base in (-1/q,-p,0,'infty')]
            assert places==[Counter({2:8})]*2+[Counter({1:16})]*2
            print(variant,'indices at -1/Q, -P, 0, infinity',places)
            print(variant,'full genus',1+4*(7-1)+sum(map(odd,places)))
            continue
        infinity=branches(F,'infty')
        minus_one=branches(F,-1)
        p3=1+q*z/u
        print(variant, 'indices at infinity / -1:',dict(infinity),dict(minus_one))
        if i==0:
            zero=branches(F,0); minus_m=branches(F,-p*q)
            B1=odd(infinity)+odd(minus_one); B2=odd(zero)+odd(minus_m)
            assert B1==8 and B2==2 and len({-1,0,-p*q})==3
            full_genus=1+4*(8-1)+(B1+B2)
            print('I independent root characters 1+u and 1+M/u, full genus',full_genus)
        else:
            B1=odd(infinity)+odd(minus_one)
            G=S.factor_list(F.subs(z,-u/q),u)[1]
            assert sorted((S.degree(g,u),n) for g,n in G)==[(1,2),(1,10),(4,2)]
            gd=next(g for g,n in G if S.degree(g,u)==4)
            assert S.gcd(gd,S.diff(F,z).subs(z,-u/q))==1
            exact_at_minus=[trend for trend in fibre(F,10,-1) if trend[3][0]==str(1/q)]
            assert len(exact_at_minus)==1 and exact_at_minus[0][:3]==(2,1,True)
            # At u=0 all branches of z/u have the same initial value, with 1+q z/u nonzero.
            powers=S.Poly(S.expand(F.subs(z,u*z)),u).terms()
            low=min(powers)[1]
            assert min(powers)[0][0]==10 and low.subs(z,-1/q)!=0
            assert S.degree(F.subs(z,-u/q),u)==S.total_degree(F)
            tails=fibre(F,10,'infty')
            assert all(t[3][:2]==('pole','1') for t in tails)
            paid_at_q=[tr for tr in fibre(F,10,q) if tr[3][:2]==('pole','1')]
            assert sum(tr[0] for tr in paid_at_q)==4 and all(tr[1]==1 for tr in paid_at_q)
            lead=S.Poly(F,z).LC()
            leaf=[g for g,n in S.factor_list(lead,u)[1] if S.degree(g,u)==3 and n==1]
            assert len(leaf)==2 and all(S.gcd(g,S.Poly(F,z).nth(9))==1 for g in leaf)
            B2=2+4+6; overlap=2
            print('II branch counts',B1,B2,'intersection',overlap)
            assert B1==8
            paid_genus=1+4*(7-1)+(B1+B2-overlap)
            print('II independently rooted construction before the last edge: genus',paid_genus)


if __name__=='__main__':
    run()
