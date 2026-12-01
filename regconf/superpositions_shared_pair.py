"""Four strict closures with two Piezas boards using the same paired product."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from cypari2 import Pari
import sympy as S

from superpositions import canonical, inspect
from superpositions_closure import u,z
from superpositions_genus import analyze
from superpositions_h27_closures import (
    closure_equation, fifth_sum, force_roots, padic_control, rational_parameters, search,
)
from superpositions_h27_more import count_brackets, find_real, rational_boundary
from superpositions_h27_root_ramification import ramification, rational_rooted_boundary


PAIR=(('P',0,(1,2),((3,4),(5,6))),('P',1,(0,3),((2,4),(5,6))))
EXTRAS=(('4',(0,1,2,5)),('4',(0,1,4,5)),('5',(0,1,2,3,5)),('5',(0,1,2,4,5)))
GENUS={(562,18,5):6,(567,10,5):4,(596,16,8):11,(596,20,10):14,
       (598,14,5):4,(598,18,7):8}
FULL_GENUS={(562,18,5):19,(567,10,5):14,(596,16,8):11,(596,20,10):14,
            (598,14,5):14,(598,18,7):23}


def decode(r,U,A):
    B=r*r-1
    p=(2*r-1)/((r-1)*(r-1))
    q=(-2*r-1)/((r+1)*(r+1))
    c,d,a,b,e=q/A,p/A,1,U/A,B/U
    x0=fifth_sum((c,a,b,e),A)-d
    x1=fifth_sum((d,a,b,e),A)-c
    return x0,x1,c,d,a,b,e


def shared(r,U,A):
    return closure_equation(decode(r,U,A),A,('5',(2,3,4,5,6)))


def chart_valid(r,U):
    return bool(U) and U!=r*r-1 and r!=Fraction(-1,2)


def models(par,R,U,A):
    v=decode(R,U,A)
    g=shared(R,U,A).numerator()
    assert g.poldegree(A)==2
    sv=[A*x for x in v]
    assert all(s.poldegree(A)<=1 for s in sv)
    for extra in EXTRAS:
        row=(*PAIR,extra)
        key=canonical(row)
        assert inspect(row)[:3]==(1,0,0)
        if key[-1]==596:
            force_roots(row)
        raw=closure_equation(v,A,extra).numerator()
        remainder=raw%g
        assert remainder.poldegree(A)==1
        r0,r1=remainder.polcoef(0,A),remainder.polcoef(1,A)
        recovered=-r0/r1
        entries=[s.polcoef(0,A)*r1-s.polcoef(1,A)*r0 for s in sv]
        factors=list(zip(*par.factor(par.polresultant(g,raw,A))))
        for f,n in factors:
            dr,du=int(f.poldegree(R)),int(f.poldegree(U))
            if not dr or not du or n<1:
                continue
            tag=key[-1],dr,du
            if not f.subst(U,R*R-1):
                print(tag,'discard U=r^2-1, which makes x4=x6',flush=True)
                continue
            zero=[i for i,s in enumerate(entries) if s.numerator()%f==0]
            collision=[(i,j) for i,j in combinations(range(7),2)
                       if (entries[i]-entries[j]).numerator()%f==0]
            if zero or collision:
                print(tag,'discard entry zeros',zero,'collisions',collision,flush=True)
                continue
            assert all((s*t-r0*r1).numerator()%f!=0 for s,t in combinations(entries,2))
            if key[-1]==567 and f.subst(R,3).subst(U,8):
                # The partner factor comes from r -> -r and exchanging x2,x3
                # and x0,x1. Keep the factor through the r=3 guard point.
                assert not f.subst(R,-3).subst(U,8)
                opposite=f.subst(R,-R)
                assert any(h.poldegree(R)==dr and h.poldegree(U)==du and not (opposite%h)
                           for h,e in factors if h!=f and e>0)
                print(tag,'symmetric companion under r -> -r',flush=True)
                continue
            print(tag,'ordinary factor',flush=True)
            Path(f'closure_shared_{tag[0]}_{dr}x{du}.txt').write_text(str(f)+'\n')
            yield tag,f,recovered,extra


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--local',action='store_true')
    parser.add_argument('--genus',action='store_true')
    parser.add_argument('--rooted',action='store_true')
    parser.add_argument('--counts',action='store_true')
    parser.add_argument('--height',type=int,default=0)
    args=parser.parse_args()
    p=Pari()
    p.default('nbthreads',1)
    p.allocatemem(64*1024**2,512*1024**2,silent=True)
    R=p('r_product')
    U=p.varhigher('u_cross')
    A=p.varhigher('a_square')
    params=(Fraction(-2),*sorted(rational_parameters(16),key=lambda x:(max(abs(x.numerator),x.denominator),x)))
    for tag,f,a2,extra in models(p,R,U,A):
        rational_boundary(p,tag,f,R,U)
        if args.genus:
            analyze(S.sympify(str(f),locals={str(R):u,str(U):z}))
        if args.rooted:
            if tag[0]==596:
                print(tag,'scale rational by square-class identities, full genus',GENUS[tag],flush=True)
                rational_rooted_boundary(p,tag,f,a2,R,U)
            else:
                ramification(p,tag,f,a2,R,U,GENUS[tag])
        if args.counts:
            count_brackets(p,tag,f,a2,R,U,(GENUS[tag],FULL_GENUS[tag]),1 if tag[0]==596 else 2)
        if args.local:
            find_real(p,tag,f,a2,R,U,params,decode)
            for prime in (2,3,5,7,11,13,17,19,23,29,31,37,41):
                padic_control(p,tag,f,a2,R,U,prime,params,decode)
        if args.height:
            search(p,tag,f,a2,extra,R,U,A,args.height,decode,shared,chart_valid,PAIR)


if __name__=='__main__':
    main()
