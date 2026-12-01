"""Exact ramification of the last square root on the Chart II slice."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sympy as S
from cypari2 import Pari

from superpositions_closure import equation_data, controls, u, z
from superpositions_kummer import Fpoly, branches


def pari_poly(par, U, Z, f):
    return par.Pol([sum(int(c)*U**j for (j,),c in S.Poly(v,u).terms())
                    for v in S.Poly(f,z).all_coeffs()],Z)


def slopes(coeffs, U, place):
    """Valuations of roots, in units of the base parameter's valuation."""
    hull = []
    for i, c in enumerate(coeffs):
        if not c:
            continue
        v = -int(c.poldegree(U)) if place is None else int(c.valuation(U-place))
        while len(hull) > 1:
            (j, w), (k, x) = hull[-2:]
            if (v-x)*(k-j) > (x-w)*(i-k):
                break
            hull.pop()
        hull.append((i,v))
    return [(Fraction(v-w,j-i),j-i) for (i,v),(j,w) in zip(hull,hull[1:])]


def norm_coefficients(par, f, a, b, Z):
    """Interpolate Res_z(f, a - T b), whose degree in T is at most deg_z(f)."""
    degree = int(f.poldegree(Z))
    values = [f.polresultant(a-i*b,Z) for i in range(degree+1)]
    T = par('edge_norm_variable')
    polynomial, basis = par(0), par(1)
    for i in range(degree+1):
        polynomial += values[0]*basis
        basis = basis*(T-i)/(i+1)
        values = [y-x for x,y in zip(values,values[1:])]
    assert polynomial.poldegree(T)==degree
    return [polynomial.polcoef(i,T) for i in range(degree+1)]


def factor_index(par, polynomial):
    factors, exponents = par.factor(polynomial)
    return {str(f):(f,int(e)) for f,e in zip(factors,exponents) if f.poldegree()>0}


def finite_branch_count(par, U, Z, f, a, b, special, q):
    indices = [factor_index(par, polynomial) for polynomial in (
        f.polresultant(a,Z), f.polresultant(b,Z), f.pollead(Z), f.poldisc(Z))]
    extra = 0
    for key, (factor, _) in {**indices[0], **indices[1], **indices[2]}.items():
        vn, vd, vl, discr = [index.get(key,(None,0))[1] for index in indices]
        degree = int(factor.poldegree(U))
        base = -factor.polcoef(0)/factor.polcoef(1) if degree == 1 else None
        if base in special:
            continue
        if (vn,vd,vl,discr)==(1,0,0,0):
            # Unit leading coefficient and separable fibre. A simple norm
            # zero is exactly one odd zero above each geometric base value.
            assert degree==16
            extra += degree
            continue
        residue = par.Mod(U,factor)
        f0, a0, b0 = [pol.subst(U,residue) for pol in (f,a,b)]
        gn, gd = [par.gcd(f0, pol) for pol in (a0,b0)]
        assert gn.poldegree(Z)==gd.poldegree(Z)==par.gcd(gn,gd).poldegree(Z)
        if vl:
            # The core character 1+Qz/u already ramifies at every pole here.
            assert gn.poldegree(Z)==0
            assert (base==q and (vl, f0.poldegree(Z))==(4,6)
                    or degree==3 and (vl, f0.poldegree(Z))==(1,9))
            assert residue!=0 and q!=0
            assert par.gcd(f0,f0.deriv(Z)).poldegree(Z)==0
            continue
        assert vn==vd
        if discr==0:
            # The two functions both have valuation one at each shared root.
            assert gn.poldegree(Z)==vn
        else:
            # A single double root with discriminant order two gives two
            # unramified branches. If the common support is that root, both
            # orders are one. A simple common root instead has both orders two.
            assert (vn, discr, gn.poldegree(Z), par.gcd(f0,f0.deriv(Z)).poldegree(Z))==(2,2,1,1)
    return extra


def run():
    F=Fpoly('II')
    P,Q,*_=map(S.Rational,controls(1))
    _,R,L,N=equation_data(1)
    n=S.cancel(N.nth(1)*R.nth(0)-N.nth(0)*R.nth(1))
    den=S.cancel(L.nth(0)*R.nth(1)-L.nth(1)*R.nth(0))
    expr=S.cancel(1+z*Q/u*n/den)
    A,B=expr.as_numer_denom()
    print('extra radicand numerator and denominator bidegrees',
          [(S.degree(x,u),S.degree(x,z)) for x in (A,B)],flush=True)
    par=Pari();U=par('ufunc');Z=par.varhigher('zfunc')
    par.allocatemem(128*1024**2, 512*1024**2, silent=True)
    par.default('nbthreads',1)
    f,a,b=[pari_poly(par,U,Z,g) for g in (F,A,B)]
    coeffs=norm_coefficients(par,f,a,b,Z)
    places=(0,-1,P,None)
    expected=([(0,4),(Fraction(-1,2),4),(-1,2)], [(0,10)], [(0,10)], [(0,8),(-1,2)])
    for place, want in zip(places,expected):
        values=slopes(coeffs,U,None if place is None else par(str(place)))
        assert values==want, (place, values)
        print('base',place,'valuation and multiplicity',values,flush=True)
    assert branches(F,0)==Counter({4:2,2:1})
    # At zero the unique index-two place must occupy the width-two segment.
    # All three normalized valuations are even. At infinity they are even
    # at index two, and all index-one places are already in the core support.
    assert branches(F,'infty')==Counter({1:6,2:2})
    special=tuple(par(str(p)) for p in places if p is not None)
    extra=finite_branch_count(par,U,Z,f,a,b,special,par(str(Q)))
    assert extra==16
    print('new branch places',extra,'complete geometric genus',1+8*(7-1)+2*(18+extra),flush=True)
    Path('closure_II_last_edge.txt').write_text(str(A)+'\n'+str(B)+'\n')


if __name__=='__main__':
    run()
