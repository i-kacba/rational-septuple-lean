"""Remaining strict zero-class closures of the double-Piezas H27 chart."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import sqrt
from pathlib import Path

from cypari2 import Pari
from cypari2.handle_error import PariError
import sympy as S

from superpositions import canonical, inspect
from superpositions_closure import u, z
from superpositions_genus import analyze
from superpositions_quotient_counts import available
from superpositions_h27_closures import (
    PAIR, closure_equation, padic_control, quotient, rational_parameters,
    real_control, scaled, search,
)


EXTRAS=(('4',(0,2,5,6)),('4',(0,4,5,6)),('4',(2,3,5,6)),('5',(0,1,3,5,6)))
GENERA={(568,5,5):(4,14),(568,6,5):(6,19),(562,5,8):(7,22),
        (563,13,11):(19,19),(598,8,8):(5,17),(598,9,9):(8,24)}


def models(par,T,W,A):
    g=quotient(T,W,A).numerator()
    v=scaled(T,W,A)
    sv=[A*x for x in v]
    assert all(s.poldegree(A)<=1 for s in sv)
    for extra in EXTRAS:
        row=(*PAIR,extra)
        key=canonical(row)
        assert inspect(row)[:3]==(1,0,0)
        raw=closure_equation(v,A,extra).numerator()
        rem=raw%g
        r0,r1=rem.polcoef(0,A),rem.polcoef(1,A)
        recovered=-r0/r1
        entries=[s.polcoef(0,A)*r1-s.polcoef(1,A)*r0 for s in sv]
        for f,mul in zip(*par.factor(par.polresultant(g,raw,A))):
            dt,dw=int(f.poldegree(T)),int(f.poldegree(W))
            if dt+dw<=2:
                continue
            tag=key[-1],dt,dw
            assert mul==1 and r1.numerator()%f!=0
            zero=[i for i,s in enumerate(entries) if s.numerator()%f==0]
            collision=[(i,j) for i,j in combinations(range(7),2)
                       if (entries[i]-entries[j]).numerator()%f==0]
            if zero or collision:
                print(tag,'excluded identically zero entries',zero,'collisions',collision,flush=True)
                if tag==(563,4,2):
                    discriminant=f.poldisc(W)/(T+1)**2
                    assert discriminant.poldegree(T)==6 and par.gcd(discriminant,discriminant.deriv(T)).poldegree()==0
                    print(tag,'degenerate genus-two sextic',discriminant,flush=True)
                continue
            assert all((s*t-r0*r1).numerator()%f!=0 for s,t in combinations(entries,2))
            print(tag,'ordinary over algebraic closure',flush=True)
            Path(f'closure_H27_{tag[0]}_{dt}x{dw}.txt').write_text(str(f)+'\n')
            yield tag,f,recovered,extra


def rational_boundary(par,tag,f,T,W):
    for t in ('0','1','-1','1/2','2','-2','1/3','2/3','-3'):
        x=par(t)
        h=f.subst(T,x)
        if not h or h.poldegree(W)<=0:
            continue
        for w in par.nfroots(None,h):
            if h.deriv(W).subst(W,w) or f.deriv(T).subst(T,x).subst(W,w):
                print(tag,'smooth rational quotient point',t,w,flush=True)
                return
    raise ValueError('Missing expected smooth quotient point')


def find_real(par,tag,f,a2,T,W,params,decode=scaled):
    delta=Fraction(1,10**24)
    for t in params:
        tt=par(str(t))
        h=f.subst(T,tt)
        if h.poldegree(W)<=0:
            continue
        D=a2.subst(T,tt)
        for w in par.polrootsreal(h):
            try:
                a2value=D.subst(W,w)
                if a2value<=0:
                    continue
                a=a2value.sqrt()
                v=tuple(a*x for x in decode(tt,w,a2value))
                if not all(abs(x)>1e-16 for x in v):
                    continue
                if not all(abs(x-y)>1e-16 and 1+x*y>1e-16 for x,y in combinations(v,2)):
                    continue
                c=Fraction(str(w))
                real_control(tag,f,a2,T,W,t,(c-delta,c+delta),decode)
            except (PariError,ValueError,ZeroDivisionError,AssertionError):
                continue
            return
    print(tag,'no certified real point in tested fibres',flush=True)


def count_brackets(par,tag,f,a2,T,W,genera=None,cover_degree=None):
    genus_base,genus_rooted=GENERA[tag] if genera is None else genera
    if cover_degree is None:
        cover_degree=1 if tag[0]==563 else 2
    ds=par.factor(f.poldisc(W))
    d=int(f.poldegree(W))
    counted=0
    for prime in map(int,S.primerange(307,1070)):
        if not available(par,ds,prime):
            continue
        mod=par.Mod(1,prime)
        model=f*mod
        disc=model.poldisc(W)
        if not disc:
            continue
        n=a2.numerator()*mod
        q=a2.denominator()*mod
        sq={i*i%prime for i in range(1,prime)}
        base,rooted,missing=0,0,1
        for t in range(prime):
            if not disc.subst(T,t):
                missing+=1
                continue
            h=model.subst(T,t)
            if h.poldegree(W)!=d:
                missing+=1
                continue
            ws=list(par.polrootsmod(h,prime))
            uv=[(n.subst(T,t).subst(W,w),q.subst(T,t).subst(W,w)) for w in ws]
            if any(not (x*y) for x,y in uv):
                missing+=1
                continue
            base+=len(ws)
            rooted+=len(ws) if cover_degree==1 else 2*sum(int(par.lift(x/y)) in sq for x,y in uv)
        bounds=((base,base+d*missing),(rooted,rooted+d*cover_degree*missing))
        for (lo,hi),g in zip(bounds,(genus_base,genus_rooted)):
            assert hi>=prime+1-2*g*sqrt(prime) and lo<=prime+1+2*g*sqrt(prime)
        print(tag,'prime',prime,'normalized quotient and rooted brackets',bounds,flush=True)
        counted+=1
        if counted==4:
            return
    raise ValueError('Missing expected count controls')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--local',action='store_true')
    parser.add_argument('--genus',action='store_true')
    parser.add_argument('--counts',action='store_true')
    parser.add_argument('--height',type=int,default=0)
    args=parser.parse_args()
    par=Pari()
    par.default('nbthreads',1)
    par.allocatemem(64*1024**2,512*1024**2,silent=True)
    T=par('h27t')
    W=par.varhigher('h27w')
    A=par.varhigher('h27a2')
    params=(Fraction(-2),*sorted(rational_parameters(20),key=lambda x:(max(abs(x.numerator),x.denominator),x)))
    shared=[]
    for tag,f,recovered,extra in models(par,T,W,A):
        existing=next((known for known,g,D in shared if f==g and (recovered-D).numerator()%f==0),None)
        if existing:
            print(tag,'same plane curve and recovered scale as',existing,flush=True)
            continue
        shared.append((tag,f,recovered))
        rational_boundary(par,tag,f,T,W)
        if args.genus:
            analyze(S.sympify(str(f),locals={'h27t':u,'h27w':z}))
        if args.counts:
            count_brackets(par,tag,f,recovered,T,W)
        if args.local:
            find_real(par,tag,f,recovered,T,W,params)
            for prime in (2,3,5,7,11,13,17,19,23,29,31,37,41):
                padic_control(par,tag,f,recovered,T,W,prime,params)
        if args.height:
            search(par,tag,f,recovered,extra,T,W,A,args.height)


if __name__=='__main__':
    main()
