"""Ramification of fixed-factor closure quotients by exact Newton polygons."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
from argparse import ArgumentParser

import sympy as S
from cypari2 import Pari

from superpositions_closure import u,z,VARIANTS


h,x=S.symbols('h x')


def charpoly(poly):
    out=S.Poly(S.expand(poly),h,x)
    v=min(i for (i,j),c in out.terms())
    reduced=sum(c*h**(i-v)*x**j for (i,j),c in out.terms())
    return reduced,S.Poly(reduced.subs(h,0),x)


def polygon(p):
    terms=S.Poly(p,x).terms()
    f={j:min(S.Poly(c,h).terms()) for (j,),c in terms}
    pts=sorted((j,d[0]) for j,(d,c) in f.items())
    assert pts[0][0]==0, ('missing constant',pts)
    hull=[]
    for pt in pts:
        while len(hull)>1:
            (a,b),(c,d)=hull[-2:]
            u0,v0=pt
            if (d-b)*(u0-c)<(v0-d)*(c-a):break
            hull.pop()
        hull.append(pt)
    for ((i,vi),(j,vj)) in zip(hull,hull[1:]):
        r=Q(vi-vj,j-i)
        if r<=0:continue
        vp=vi+r*i
        char=sum(c*x**(a-i) for a,((d,),c) in f.items() if d+r*a==vp)
        yield r, S.Poly(char,x)


def shift_terms(terms,den,num,alpha):
    out={}
    for (i,j),c in terms.items():
        for k in range(j+1):
            key=(den*i+num*j,k)
            out[key]=out.get(key,0)+comb(j,k)*c*alpha**(j-k)
    return {key:v for key,v in out.items() if v!=0}


def numberfield_branch(poly,factor,multiplicity,index,trail):
    """Resolve a repeated root over the number field of its first residue."""
    pari=Pari()
    k=pari.varhigher('newton_residue')
    Y=pari.varhigher('newton_characteristic')
    alpha=pari.Mod(k,pari.Pol([pari(str(c)) for c in factor.all_coeffs()],k))
    terms={(i,j):pari(str(c)) for (i,j),c in S.Poly(poly,h,x).terms()}
    terms=shift_terms(terms,1,0,alpha)
    for step in range(10):
        vals={}
        for (i,j),c in sorted(terms.items()):
            vals.setdefault(j,(i,c))
        # Follow only roots specializing to zero after the translation.
        points=sorted((j,v[0]) for j,v in vals.items())
        hull=[]
        for pt in points:
            while len(hull)>1:
                (a,b),(c,d)=hull[-2:]
                if (d-b)*(pt[0]-c)<(pt[1]-d)*(c-a):break
                hull.pop()
            hull.append(pt)
        out=[]
        shift=None
        for (i,vi),(j,vj) in zip(hull,hull[1:]):
            rr=Q(vi-vj,j-i)
            if rr<=0:continue
            res=[vals[a][1] if a in vals and vals[a][0]+rr*a==vi+rr*i else 0
                 for a in range(i,j+1)]
            if j-i==2 and res[1]*res[1]-4*res[0]*res[2]==0:
                shift=(rr,-res[1]/(2*res[2]))
                break
            characteristic=pari.Pol(res[::-1],Y)
            assert pari.gcd(characteristic,characteristic.deriv(Y)).poldegree(Y)==0
            out.append(((j-i)*factor.degree(),index*rr.denominator,True,trail+(str(rr),'over residue field')))
        if shift is None:
            assert sum(a for a,*tail in out)==multiplicity*factor.degree(), (out,factor)
            return out
        rr,a=shift
        terms=shift_terms(terms,rr.denominator,rr.numerator,a)
        index*=rr.denominator
        trail+=('double root at '+str(rr),)
    raise ValueError(f'Unresolved double root {trail}')


def near0(p,root_mult,index=1,depth=0,trail=()):
    if depth>10:return [(root_mult,index,False,trail+('depth limit',))]
    out=[]
    for r,ch in polygon(p):
        for fac,mul in S.factor_list(ch)[1]:
            if mul==1:
                out.append((fac.degree(),index*r.denominator,True,trail+(str(r),str(fac.as_expr()))))
            elif fac.degree()==1:
                shift=-fac.nth(0)/fac.nth(1)
                NX,terms=charpoly(p.subs({h:h**r.denominator,x:h**r.numerator*(shift+x)},simultaneous=True))
                assert terms.nth(0)==0
                out.extend(near0(NX,mul,index*r.denominator,depth+1,trail+(str(r),str(shift))))
            else:
                NX,_=charpoly(p.subs({h:h**r.denominator,x:h**r.numerator*x},simultaneous=True))
                out.extend(numberfield_branch(NX,fac,mul,index*r.denominator,
                                              trail+(str(r),str(fac.as_expr()))))
    assert sum(q for q,e,known,_, in out)==root_mult, (out,root_mult,p)
    return out


def fibre(poly,degree,place):
    if place=='infty':
        pp=poly.subs({u:1/h,z:x})*h**S.degree(poly,u)
    else:
        pp=poly.subs({u:place+h,z:x})
    p0,C=charpoly(S.cancel(pp)); out=[]
    for fac,mul in S.factor_list(C)[1]:
        if mul==1:
            out.append((fac.degree(),1,True,(str(fac.as_expr()),)))
        elif fac.degree()==1:
            shift=-fac.nth(0)/fac.nth(1)
            out.extend(near0(S.expand(p0.subs(x,x+shift)),mul,trail=(str(shift),)))
        else:
            out.extend(numberfield_branch(p0,fac,mul,1,(str(fac.as_expr()),)))
    if C.degree()<degree:
        reciprocal=S.expand(S.cancel(x**degree*p0.subs(x,1/x)))
        out.extend(near0(reciprocal,degree-C.degree(),trail=('pole',)))
    assert sum(q for q,*_ in out)==degree
    return out


def paridata(F):
    par=Pari();T=par('u_gen');Y=par.varhigher('z_gen')
    par.allocatemem(32*1024**2,256*1024**2,silent=True)
    par.default('nbthreads',1)
    au=[sum(int(c)*T**j for (j,),c in S.Poly(v,u).terms()) for v in S.Poly(F,z).all_coeffs()]
    pol=par.Pol(au,Y); fs=par.factor(par.poldisc(pol,Y));
    return par,T,Y,au,pol,fs


def analyze(F):
    par,UU,Y,au,pol,fs=paridata(F)
    D=int(pol.poldegree(Y)); lower=Q(0); upper=Q(0)
    for fac,ex in zip(fs[0],fs[1]):
        a,m=int(fac.poldegree()),int(ex)
        if m==1:
            lower+=a;upper+=a; print('simple',a,'contribution',a);continue
        if a==1:
            v=Q(str(-fac.polcoef(0)/fac.polcoef(1)))
            tail=fibre(F,D,S.Rational(v))
            print('rational',v,tail,flush=True)
            for q,k,known,desc in tail:
                lower+=q*(1-Q(1,k));upper+=q*(1-Q(1,k)) if known else q
            continue
        residue=par.Mod(UU,fac)
        cert=par.Pol([par.subst(c,UU,residue) for c in au],Y)
        if cert.poldegree(Y)==D:
            g=par.gcd(cert,cert.deriv(Y))
            gdeg=int(g.poldegree(Y))
            r=None
            if gdeg==1:
                # One double root. Its two branches have odd discriminant
                # order exactly when they join in an index-two place.
                r=a*(m%2)
            elif gdeg==2 and m==2:
                r=2*a
            elif (gdeg==2 and m==4 and par.gcd(g,g.deriv(Y)).poldegree(Y)==0
                  and par.gcd(g,pol.deriv(UU).subst(UU,residue)).poldegree(Y)==2):
                # Two singular double roots. Both local discriminant orders
                # are at least two, so both are exactly two and unramified.
                r=0
            if r is not None:
                lower+=r;upper+=r
                print('algebraic discr degree',a,'exponent',m,'gcd',gdeg,'contribution',r,flush=True)
                continue
        print('unhandled algebraic fibre',a,m,flush=True)
        lower+=a*(m%2);upper+=a*min(m,D-1)
    tail=fibre(F,D,'infty')
    print('infty',tail)
    for q,k,known,desc in tail:
        lower+=q*(1-Q(1,k));upper+=q*(1-Q(1,k)) if known else q
    print('ramification',lower,upper,'genus bounds',1-D+lower/2,1-D+upper/2,flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('variant',choices=VARIANTS)
    args=parser.parse_args()
    F=S.sympify(Path('closure_'+args.variant+'.txt').read_text().splitlines()[0])
    analyze(F)
