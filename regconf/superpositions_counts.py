"""Exact counts on the unramified affine opens, with normalization brackets."""
from math import sqrt
from fractions import Fraction as Q
from pathlib import Path
from argparse import ArgumentParser

import sympy as S
from cypari2 import Pari

from superpositions_closure import controls,u,z
from superpositions_genus import paridata
from superpositions_kummer import Fpoly
from superpositions_quotient_counts import available, coeff_mod


def run():
    for i,variant in enumerate(('I','II')):
        F=S.sympify(Path('closure_'+variant+'.txt').read_text().splitlines()[0],locals={'u':u,'z':z})
        par,U,W,coeffs,poly,ds=paridata(F)
        p0,q0,*_=controls(i)
        genera=(8,39) if i==0 else (7,43)
        print(variant,'quotient and rooted genera',genera)
        for p in (257,277,307,337,373,409,433,487,523,587):
            if (p0*q0).denominator%p==0 or not (p0*q0).numerator%p or (p0*q0)==0:
                continue
            D=par.Mod(1,p)
            seen=par(D)
            for span in ds[0]:
                sp=D*span
                if sp.poldegree()!=span.poldegree() or par.gcd(sp,sp.deriv()).poldegree()>0 or par.gcd(sp,seen).poldegree()>0:
                    break
                seen*=sp
            else:
                tested=0;nq=0;nr=0;exceptional=1
                qp=q0.numerator*pow(q0.denominator,-1,p)%p
                mp=(p0*q0).numerator*pow((p0*q0).denominator,-1,p)%p
                residues={j*j%p for j in range(1,p)}
                for uu in range(p):
                    if uu==0 or (1+uu)%p==0 or (i==0 and (mp+uu)%p==0) or par.subst(seen,U,uu)==0:
                        exceptional+=1
                        continue
                    co=[par.subst(c,U,uu)*D for c in coeffs]
                    pol=par.Pol(co,W)
                    if pol.poldegree(W)!=10:
                        exceptional+=1
                        continue
                    vec=[int(par.lift(x)) for x in par.polrootsmod(pol,p)]
                    if i==1 and any((1+qp*zz*pow(uu,-1,p))%p==0 for zz in vec):
                        exceptional+=1
                        continue
                    tested+=1;nq+=len(vec)
                    if (1+uu)%p not in residues:continue
                    for zz in vec:
                        rhs=(1+(mp if i==0 else qp*zz)*pow(uu,-1,p))%p
                        if rhs in residues:nr+=4
                assert tested+exceptional==p+1
                q_bound=(nq,nq+10*exceptional)
                r_bound=(nr,nr+40*exceptional)
                for G,(lo,hi) in zip(genera,(q_bound,r_bound)):
                    assert hi>=p+1-2*G*sqrt(p) and lo<=p+1+2*G*sqrt(p)
                print(p,'excluded base fibres',exceptional,'quotient',q_bound,'rooted',r_bound)


def strict_counts():
    F=Fpoly('strict')
    par,U,Y,_,poly,ds=paridata(F)
    P,Q0=Q(3),Q(-5,9)
    completed=0
    for p in S.primerange(257,667):
        if not available(par,ds,p):
            continue
        sq={j*j%p for j in range(1,p)}
        a,b=(coeff_mod(f,p) for f in (P,Q0))
        reduced=poly*par.Mod(1,p)
        disc=reduced.poldisc(Y)
        exceptional,nq,nr=1,0,0
        for s in range(p):
            if not (s and (s+1)%p and (s+a*b)%p and disc.subst(U,s)):
                exceptional+=1
                continue
            fibre=reduced.subst(U,s)
            if fibre.poldegree(Y)!=12:
                exceptional+=1
                continue
            roots=[int(par.lift(r)) for r in par.polrootsmod(fibre,p)]
            inv=pow(s,-1,p)
            values=[(r,(1+b*r*inv)*(r+a*s)*(1+s)*(1+a*b*inv)*pow(r,-1,p)%p)
                    for r in roots if r]
            if len(roots)!=len(values) or any(not k for _,k in values):
                exceptional+=1
                continue
            nq+=len(values)
            nr+=4*sum(r in sq and k in sq for r,k in values)
        brackets=((nq,nq+12*exceptional),(nr,nr+48*exceptional))
        for g,(lo,hi) in zip((9,57),brackets):
            assert hi>=p+1-2*g*sqrt(p) and lo<=p+1+2*g*sqrt(p)
        print('strict',p,'excluded',exceptional,'quotient and rooted brackets',brackets,flush=True)
        completed+=1
        if completed==6:
            return
    raise ValueError('Fewer than six point-count controls')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--strict',action='store_true')
    if parser.parse_args().strict:
        strict_counts()
    else:
        run()
