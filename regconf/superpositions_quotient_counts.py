"""Point counts on normalized quotients using local branch records."""
from math import factorial, sqrt
from argparse import ArgumentParser
from fractions import Fraction as Q

import sympy as S

from superpositions_genus import fibre, paridata, x
from superpositions_kummer import Fpoly, ratio_projection
from superpositions_closure import controls


def coeff_mod(q,prime):
    q=Q(q)
    return (q.numerator*pow(q.denominator,-1,prime))%prime


def roots_poly(par, Y, coeffs, p):
    pol=par.Pol([par.Mod(coeff_mod(q, p), p) for q in coeffs],Y)
    if pol==0:raise ValueError('Degree loss in reduction')
    return [int(par.lift(y)) for y in par.polrootsmod(pol,p)]


def available(par,ds,prime):
    mod=par.Mod(1,prime);acc=mod
    for f in ds[0]:
        F=f*mod
        if F.poldegree()!=f.poldegree() or par.gcd(F,F.deriv()).poldegree()>0 or par.gcd(F,acc).poldegree()>0:
            return False
        acc*=F
    return True


def normal_at_special(par,Y,records,prime):
    count=0
    for amount,e,known,track in records:
        assert known and amount%e==0
        if amount==e:
            count+=1
        else:
            witness=track[-3] if track[-1]=='over residue field' else track[-1]
            coeffs=S.Poly(S.sympify(witness),x).all_coeffs()
            assert len(coeffs)-1==amount//e,(track,amount,e)
            count+=len(roots_poly(par,Y,coeffs,prime))
    return count


def affine_generic(proof, coeffs, u0, p):
    par,U,Y,finite,derivs=proof
    d=finite(pol=coeffs,uu=u0,prime=p)
    if d.poldegree(Y)<9:raise ValueError('Multiple poles outside rational exceptions')
    count=10-int(d.poldegree(Y))
    vals=[int(par.lift(w)) for w in par.polrootsmod(d,p)]
    W=[finite(pol=c,uu=u0,prime=p) for c in derivs]
    dy=d.deriv(Y)
    for t in vals:
        if par.subst(dy,Y,t)!=0 or par.subst(W[0],Y,t)!=0:
            count+=1
        else:
            # Ordinary node with nonvertical tangents: solve the tangent slope quadratic.
            ad=par.lift(par.subst(dy.deriv(Y),Y,t))
            bd=par.lift(2*par.subst(W[1],Y,t))
            cd=par.lift(par.subst(W[2],Y,t))
            if not ad or (int(bd)**2-4*int(ad)*int(cd))%p==0:
                raise ValueError('Bad node reduction')
            count+=len(roots_poly(par,Y,[int(ad),int(bd),int(cd)],p))
    return count


def tangent_roots(par, U, Y, pol, u0, y0, p):
    """Separate two unramified branches with tangent contact of order two."""
    mod=par.Mod(1,p)
    a={}
    for i in range(5):
        shifted=(mod*pol).derivn(i,U).subst(U,u0)
        for j in range(5-i):
            a[i,j]=shifted.derivn(j,Y).subst(Y,y0)/(factorial(i)*factorial(j))
    A=a[0,2]
    if not A:
        raise ValueError('Higher multiplicity in special fibre')
    B,C=a[1,1],a[2,0]
    slope=-B/(2*A)
    if A*slope*slope+B*slope+C or sum(a[3-j,j]*slope**j for j in range(4)):
        raise ValueError('Unexpected contact in double fibre')
    lin=sum(j*a[3-j,j]*slope**(j-1) for j in range(1,4))
    const=sum(a[4-j,j]*slope**j for j in range(5))
    if not lin*lin-4*A*const:
        raise ValueError('Bad reduction of the normalized branch pair')
    return len(roots_poly(par,Y,[int(par.lift(v)) for v in (A,lin,const)],p))


def h25_counts():
    G=ratio_projection(Fpoly('H25'))
    ad,bc,*_=controls(2)
    par,U,Y,_,pol,ds=paridata(G)
    rational=(Q(1),Q(921875,592704))
    exact={r:fibre(G,16,S.Rational(r)) for r in (*rational,0)}
    infinity=fibre(G,16,'infty')
    lead=pol.pollead(Y)
    assert (lead/(U-1)**8).poldegree(U)==0
    completed=0
    for p in S.primerange(257,667):
        if not available(par,ds,p):
            continue
        try:
            P0,Q0=(coeff_mod(v,p) for v in (ad,bc))
            P0,Q0=par.Mod(P0,p),par.Mod(Q0,p)
            minusQ=int(par.lift(-1/Q0)); minusP=int(par.lift(-P0))
            specials={coeff_mod(r,p):v for r,v in exact.items()}
            if len(set(specials)|{minusQ,minusP})!=5:
                continue
            sq={n*n%p for n in range(1,p)}
            n_base=normal_at_special(par,Y,infinity,p)
            n_root=2*n_base
            reduced=pol*par.Mod(1,p)
            du=reduced.deriv(U)
            for s in range(p):
                if s in specials:
                    local=normal_at_special(par,Y,specials[s],p)
                    n_base+=local
                    if s==0:
                        n_root+=2*local
                        continue
                    vals=1+Q0*s,1+P0/s
                    n_root+=4*local*all(int(par.lift(v)) in sq for v in vals)
                    continue
                specialized=reduced.subst(U,s)
                if specialized.poldegree(Y)!=16:
                    raise ValueError('Unexpected pole in ratio projection')
                dy=specialized.deriv(Y)
                other=du.subst(U,s)
                is_branch=s in (minusQ,minusP)
                for y in par.polrootsmod(specialized,p):
                    den=other.subst(Y,y)
                    ddy=dy.deriv(Y).subst(Y,y)
                    if is_branch:
                        if dy.subst(Y,y)!=0 or not den*ddy:
                            raise ValueError('Bad reduction at index-two place')
                        n_base+=1
                        deriv=Q0 if s==minusQ else -1/P0
                        vals=-ddy*deriv/(2*den),1-P0*Q0
                        n_root+=4*all(int(par.lift(v)) in sq for v in vals)
                        continue
                    local=1
                    if not (dy.subst(Y,y) or den):
                        a=ddy; b=2*other.deriv(Y).subst(Y,y)
                        c=du.deriv(U).subst(U,s).subst(Y,y)
                        if not a:
                            raise ValueError('Bad reduction at a double root')
                        if b*b-4*a*c:
                            local=len(roots_poly(par,Y,[int(par.lift(v)) for v in (a,b,c)],p))
                        else:
                            local=tangent_roots(par,U,Y,reduced,s,y,p)
                    n_base+=local
                    vals=1+Q0*s,1+P0/s
                    n_root+=4*local*all(int(par.lift(v)) in sq for v in vals)
        except (ValueError,ZeroDivisionError) as e:
            print(p,'skipped',e,flush=True)
            continue
        for n,g in ((n_base,7),(n_root,57)):
            assert abs(n-(p+1))<=2*g*sqrt(p)
        print('H25',p,n_base,n_root,flush=True)
        completed+=1
        if completed==6:
            return
    raise ValueError('Fewer than six point-count controls')


def run():
    for variant,g in (('I',8),('II',7)):
        F=Fpoly(variant)
        par,U,Y,co,pol,fs=paridata(F)
        rational={Q(str(-f.polcoef(0)/f.polcoef(1))) for f,m in zip(fs[0],fs[1])
                  if f.poldegree()==1 and int(m)>1}
        branches={T:fibre(F,10,S.Rational(T)) for T in rational}
        branches['infty']=fibre(F,10,'infty')
        derivatives=[[x.deriv(U) for x in co],
                     [k*val.deriv(U) for k,val in zip(range(10,0,-1),co)],
                     [x.deriv(U).deriv(U) for x in co]]
        def finite(pol,uu,prime):
            return par.Pol([par.Mod(par.subst(c,U,uu),prime) for c in pol],Y)
        print(variant,'genus',g,flush=True)
        for p in (257,277,307,337,373,409,433,487,523,587):
            if not available(par,fs,p):continue
            try:
                specials={coeff_mod(v,p):r for v,r in branches.items() if v!='infty'}
                if len(specials)!=len(rational):continue
                count=normal_at_special(par,Y,branches['infty'],p)
                proof=(par,U,Y,finite,derivatives)
                for u0 in range(p):
                    count+=normal_at_special(par,Y,specials[u0],p) if u0 in specials else affine_generic(proof,co,u0,p)
            except (ValueError,ZeroDivisionError) as e:
                print(p,'skipped',e,flush=True);continue
            print(p,count,flush=True)
            assert abs(count-(p+1))<=2*g*sqrt(p)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--h25',action='store_true')
    if parser.parse_args().h25:
        h25_counts()
    else:
        run()
