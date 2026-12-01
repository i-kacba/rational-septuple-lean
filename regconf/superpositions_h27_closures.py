"""Strict zero-class closures on the double-Piezas surface of rStation 84."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, prod, sqrt
from pathlib import Path

from cypari2 import Pari
from cypari2.handle_error import PariError
import sympy as S

from superpositions import add, atom, bit, canonical, inspect, square_rows
from superpositions_closure import esym, r5quad, sqrtq, u, z
from superpositions_genus import analyze
from superpositions_kummer import XYZ
from superpositions_quotient_counts import available
from superpositions_strict_local import Interval
from superpositions_weak import pieces, regular, square


PAIR=(('P',5,(3,6),((0,4),(1,2))),('P',6,(4,5),((0,2),(1,3))))
EXTRAS=[('5',(0,3,4,5,6)),('5',(1,2,3,5,6))]
REAL_BRACKETS={
    (595,13):('-2.601604643561940804578085473853','-2.601604643561940804578085473852'),
    (595,14):('-1.633640779291521440638894350725','-1.633640779291521440638894350724'),
    (600,16):('-2.708508671639390468236609187763','-2.708508671639390468236609187762'),
}
BOUNDARY={(595,13):(2,2),(595,14):(-2,2),(600,16):(Fraction(7,8),Fraction(1,2))}


def as_fraction(v):
    return Fraction(int(v.numerator()),int(v.denominator()))


def fifth_sum(v, A):
    """Sum of the two regular fifths in coordinates scaled by the first entry."""
    leading,linear,_=r5quad(v,A)
    return (0-linear)/leading


def scaled(t,w,A):
    p,z=t*t-1,w*w-1
    q,k=(2*t-1)/((t-1)*(t-1)),(2*w-1)/((w-1)*(w-1))
    a,b,c,d,e=1,z/p,p/A,q*p/(A*z),k/A
    x0=fifth_sum((a,b,c,d),A)-e
    x1=fifth_sum((a,b,c,e),A)-d
    return a,b,c,d,e,x0,x1


def quotient(t,w,A):
    p,z=t*t-1,w*w-1
    q,k=(2*t-1)/(t-1)**2,(2*w-1)/(w-1)**2
    L=1+z/p+2*z
    M=p+q*k*p-q*p/z-k
    J=q*p*k/z
    return (L*A+M)**2-4*t*t*w*w*(1+A*z/p)*(A+J)


def closure_equation(v,A,extra):
    if extra in EXTRAS:
        core=tuple(v[i] for i in extra[1] if i!=5)
        leading,linear,_=r5quad(core,A)
        return leading*v[5]+linear
    block=tuple(v[i] for i in extra[1])
    total=sum(block)-(A*A*prod(block) if len(block)==5 else 0)
    return A*total*total-4*(1+A*esym(block,2)+A*A*esym(block,4))


def force_roots(row):
    pivots={}
    blocks=set()
    for mark in row:
        r4,r5,_,_=atom(mark)
        blocks|=r4|r5
        if mark[0]=='P':
            for pair in mark[3]:
                add(pivots,bit(*pair))
            add(pivots,bit(*mark[2])^XYZ)
    for block in blocks:
        for mask in square_rows(block):
            add(pivots,mask^XYZ)
    assert len(pivots)==22


def scale_root(tag,w,A,v):
    """An explicit square root of A from three incidence identities."""
    a,b,c,d,e,x0,x1=v
    if tag[0]==595:
        T=(a,e,x0)
        V=(d,x1)
        opposite=(a+e-b-c)/(A*A*a*b*c*e-1)
    else:
        T=(b,d,x1)
        V=(c,x0)
        opposite=(a+e-c-x0)*(w-1)/(2*w)
    triple=(c-sum(T)-2*A*prod(T))/2
    split=(A*A*prod((*T,*V))+2*A*prod(T)+sum(T)-sum(V))/2
    return split/(triple*opposite)


def verify_scale(par,tag,f,a2,T,W):
    h=f.subst(T,-2)
    D=a2.subst(T,-2)
    checked=0
    for f0,_ in zip(*par.factor(h)):
        if f0.poldegree(W)<2:
            continue
        w=par.Mod(W,f0)
        try:
            A=D.subst(W,w)
            b=scale_root(tag,w,A,scaled(par(-2),w,A))
        except PariError:
            continue
        assert b*b==A
        checked+=1
    assert checked
    print(tag,'explicit scale identities checked over degree',h.poldegree(W),'specialization',flush=True)


def models(par,T,W,A):
    g=quotient(T,W,A)
    v=scaled(T,W,A)
    for extra in EXTRAS:
        row=(*PAIR,extra)
        key=canonical(row)
        assert inspect(row)[:3]==(1,0,0)
        force_roots(row)
        core=tuple(v[i] for i in extra[1] if i!=5)
        leading,linear,constant=r5quad(core,A)
        assert constant.numerator()%g==0
        raw=(leading*v[5]+linear).numerator()
        remainder=raw%g.numerator()
        assert remainder.poldegree(A)==1
        a2=-remainder.polcoef(0,A)/remainder.polcoef(1,A)
        factors,exponents=par.factor(par.polresultant(g.numerator(),raw,A))
        print('Norm',key,'linear factors',[(str(f),int(n)) for f,n in zip(factors,exponents)
                                        if f.poldegree(T)<=1 and f.poldegree(W)<=1],flush=True)
        for f,n in zip(factors,exponents):
            if f.poldegree(W)<=1:
                continue
            assert n==1
            du,dv=int(f.poldegree(T)),int(f.poldegree(W))
            tag=(key[-1],du)
            t0,w0=(par(str(x)) for x in BOUNDARY[tag])
            assert not f.subst(T,t0).subst(W,w0) and f.deriv(W).subst(T,t0).subst(W,w0)
            Path(f'closure_H27_{tag[0]}_{tag[1]}.txt').write_text(str(f)+'\n')
            print('Orbit',key,'plane factor',(du,dv),'smooth rational boundary',BOUNDARY[tag],flush=True)
            yield tag,f,a2,extra


def quotient_counts(par,tag,f,T,W):
    genera={(595,13):19,(595,14):20,(600,16):26}
    ds=par.factor(f.poldisc(W))
    degree=int(f.poldegree(W))
    count=0
    for prime in S.primerange(307,977):
        p=int(prime)
        if not available(par,ds,p):
            continue
        f0=f*par.Mod(1,p)
        d0=f0.poldisc(W)
        if not d0:
            continue
        lower,omitted=0,1  # infinity in the base
        for t in range(p):
            pol=f0.subst(T,t)
            if not d0.subst(T,t) or pol.poldegree(W)!=degree:
                omitted+=1
            else:
                lower+=len(par.polrootsmod(pol,p))
        upper=lower+degree*omitted
        assert upper>=p+1-2*genera[tag]*sqrt(p) and lower<=p+1+2*genera[tag]*sqrt(p)
        print(tag,'prime',p,'normalized point-count bracket',(lower,upper),flush=True)
        count+=1
        if count==4:
            return
    raise ValueError('Fewer than four count controls')


def poly_interval(f,W,w):
    value=Interval(0)
    degree=int(f.poldegree(W)) if f else -1
    for j in range(degree,-1,-1):
        value=value*w+as_fraction(f.polcoef(j,W))
    return value


def real_control(tag,f,a2,T,W,t=Fraction(-2),bracket=None,decode=scaled):
    lo,hi=map(Fraction,REAL_BRACKETS[tag] if bracket is None else bracket)
    w=Interval(lo,hi)
    tt=str(t)
    h=f.subst(T,tt)
    left,right=(poly_interval(h,W,Interval(coord)).lo for coord in (lo,hi))
    assert left*right<0 and poly_interval(h.deriv(W),W,w)
    D=a2.subst(T,tt)
    A=poly_interval(D.numerator(),W,w)/poly_interval(D.denominator(),W,w)
    a=A.sqrt()
    v=tuple(a*x for x in decode(t,w,A))
    assert all(v) and all((x-y) and (1+x*y).lo>0 for x,y in combinations(v,2))
    print(tag,'real control at t',t,'w in',(str(lo),str(hi)),flush=True)


def p_square(i,prime):
    return bool(i and i.padicprec(prime)>i.valuation(prime)+(2 if prime==2 else 0)
                and i.issquare())


def padic_control(par,tag,f,a2,T,W,prime,parameters,decode=scaled):
    for t in parameters:
        tt=par(str(t))
        h=f.subst(T,tt)
        D=a2.subst(T,tt)
        if h.poldegree(W)<=0:
            continue
        for approx in par.polrootspadic(h,prime,48):
            if not approx:
                continue
            k=int(approx.valuation(prime))
            scale=par(prime)**k
            b0=approx.lift()/scale
            integral=h.subst(W,scale*W)
            integral/=par(prime)**min(c.valuation(prime) for c in integral.Vecrev() if c)
            derivative=integral.deriv(W).subst(W,b0)
            if not derivative:
                continue
            d=int(derivative.valuation(prime))
            residual=integral.subst(W,b0)
            order=int(residual.valuation(prime)) if residual else 49+2*d
            if order<=2*d:
                continue
            w=scale*(b0+par(f'O({prime}^{order-d})'))
            try:
                A=D.subst(W,w)
                if not p_square(A,prime):
                    continue
                a=A.sqrt()
                v=tuple(a*x for x in decode(tt,w,A))
                if not (all(v) and all((x-y) and p_square(1+x*y,prime) for x,y in combinations(v,2))):
                    continue
            except (PariError,ZeroDivisionError,ValueError):
                continue
            print(tag,'Hensel control p',prime,'t',t,'scale',scale,'centre',b0,
                  'residual/derivative orders',(order,d),flush=True)
            return True
    print(tag,'no p-adic point in tested fibres at',prime,flush=True)
    return False


def rational_parameters(height):
    for denominator in range(1,height+1):
        for numerator in range(-height,height+1):
            if gcd(numerator,denominator)!=1:
                continue
            q=Fraction(numerator,denominator)
            if q not in (0,-1,1,Fraction(1,2)):
                yield q


def residue_sieve(par,f,T,W):
    degree=int(f.poldegree(W))
    sieve=[]
    for p0 in S.primerange(29,199):
        p=int(p0)
        g=f*par.Mod(1,p)
        failing=set()
        for t in range(p):
            h=g.subst(T,t)
            if h.poldegree(W)==degree and not len(par.polrootsmod(h,p)):
                failing.add(t)
        if failing:
            inverse=[0]+[pow(x,-1,p) for x in range(1,p)]
            sieve.append((p,failing,inverse))
    return sieve


def recover_a2(par,n,d,tt,ww,W,A,extra,decode,shared):
    numerator,denominator=n.subst(W,ww),d.subst(W,ww)
    if denominator:
        return [numerator/denominator]
    g=shared(tt,ww,A).numerator()
    v=decode(tt,ww,A)
    constraint=closure_equation(v,A,extra).numerator()
    return list(par.nfroots(None,par.gcd(g,constraint)))


def valid_chart(t,w):
    return w not in (0,-1,1,Fraction(1,2),t,-t) and t*(w-1)!=w


def search(par,tag,f,a2,extra,T,W,A,height,decode=scaled,shared=quotient,
           valid=valid_chart,pair=PAIR):
    scanned,tested,roots,guarded=0,0,0,0
    sieve=residue_sieve(par,f,T,W)
    d0,n0=a2.denominator(),a2.numerator()
    for t in rational_parameters(height):
        scanned+=1
        if any(t.denominator%p and t.numerator*inv[t.denominator%p]%p in bad for p,bad,inv in sieve):
            continue
        tt=par(str(t))
        h=f.subst(T,tt)
        if h.poldegree(W)<=0:
            continue
        tested+=1
        n,d=n0.subst(T,tt),d0.subst(T,tt)
        for ww in par.nfroots(None,h):
            roots+=1
            w=as_fraction(ww)
            if not valid(t,w):
                guarded+=1
                continue
            try:
                candidates=recover_a2(par,n,d,tt,ww,W,A,extra,decode,shared)
            except (PariError,ZeroDivisionError):
                continue
            for a2val in candidates:
                a2q=as_fraction(a2val)
                a=sqrtq(a2q)
                if not a:
                    continue
                v=tuple(a*x for x in decode(t,w,a2q))
                if not all(v) or len(set(v))!=7:
                    guarded+=1
                    continue
                assert all(not pieces(v,m[3]) for m in pair)
                assert not regular(tuple(v[j] for j in extra[1]))
                if all(square(1+x*y) for x,y in combinations(v,2)):
                    print('SEPTUPLE',tuple(map(str,v)),flush=True)
    print(tag,'parameter fibres',scanned,'exact fibres',tested,
          'quotient roots',roots,'guarded decodes',guarded,flush=True)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--local',action='store_true')
    parser.add_argument('--genus',action='store_true')
    parser.add_argument('--height',type=int,default=0)
    args=parser.parse_args()
    par=Pari()
    par.default('nbthreads',1)
    par.allocatemem(64*1024**2,512*1024**2,silent=True)
    T,W=par('h27t'),par('h27w')
    A=par.varhigher('h27a2')
    for tag,f,a2,extra in models(par,T,W,A):
        verify_scale(par,tag,f,a2,T,W)
        if args.genus:
            analyze(S.sympify(str(f),locals={'h27t':u,'h27w':z}))
            quotient_counts(par,tag,f,T,W)
        if args.local:
            real_control(tag,f,a2,T,W)
            for prime in (2,3):
                assert padic_control(par,tag,f,a2,T,W,prime,(Fraction(-2),))
            params=(Fraction(-2),*rational_parameters(12))
            for prime in (5,7,11,13,17,19,23,29,31,37,41):
                padic_control(par,tag,f,a2,T,W,prime,params)
        if args.height:
            search(par,tag,f,a2,extra,T,W,A,args.height)


if __name__=='__main__':
    main()
