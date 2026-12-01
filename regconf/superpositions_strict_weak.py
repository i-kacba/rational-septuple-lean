"""Zero-boundary hunt in the unique strict zero-class surface of the census."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import gcd, lcm
import sympy as S
from cypari2 import Pari

from superpositions_closure import r5quad, roots, sqrtq
from superpositions_weak import regular, smooth_guard


def sext(a,r):
    p=r*r-1;q=(2*r-1)/(r-1)**2
    try:
        b=p/a;c=a+b+2*r;d=q/c
    except ZeroDivisionError:
        return None
    core=(a,b,c,d)
    if 0 in core or len(set(core))!=4 or any(sqrtq(1+x*y) is None for x,y in combinations(core,2)):
        return None
    ef=roots(r5quad(core,1))
    if len(ef)!=2 or len(set((*core,*ef)))!=6 or 0 in ef:
        return None
    e,f=ef
    if regular((e,f,a,d))!=0:
        return None
    vals=(Q(0),e,f,a,b,c,d)
    assert all(sqrtq(1*x*y+1) is not None for x,y in combinations(vals,2))
    return vals


@cache
def boundary_polynomial():
    a,r=S.symbols('a r')
    A,R=S.QQ.frac_field(a,r).gens
    p=R*R-1;q=(2*R-1)/(R-1)**2;m=p*q
    b=p/A;c=A+b+2*R;d=q/c
    L=(m-1)**2
    U=2*((A+b)*(1+2*q+m)+(c+d)*(1+2*p+m))/L
    closure=(A+d-U)**2-4*(1+A*d)*(A+b-c-d)**2/L
    factors=S.factor_list(closure.numer.as_expr(),a,r)[1]
    P=next(f for f,e in factors if S.degree(f,a)==5)
    assert all(S.degree(f,a)==1 for f,e in factors if f!=P)
    return a,r,P


def main():
    arg=ArgumentParser(description=__doc__);arg.add_argument('height',type=int)
    H=arg.parse_args().height
    a,r,P=boundary_polynomial()
    coeffs=[[(j,int(c)) for (j,),c in S.Poly(v,r).terms()] for v in S.Poly(P,a).all_coeffs()]
    degree=max(j for terms in coeffs for j,_ in terms)
    pari=Pari(); tried=0; nz=0; hits=0
    for den in range(1,H+1):
        den_p=[den**i for i in range(degree+1)]
        for num in range(-H,H+1):
            if not num or gcd(num,den)!=1 or abs(num)==den or 2*num==den:
                continue
            rr=Q(num,den);tried+=1
            powers=[num**j*den_p[degree-j] for j in range(degree+1)]
            fs=[sum(v*powers[j] for j,v in terms) for terms in coeffs]
            gp=pari.Pol(fs)
            if gp.poldegree()<1:continue
            for r0 in pari.nfroots(None,gp):
                nz+=1
                vv=sext(Q(str(r0)),rr)
                if not vv:continue
                hits+=1
                row=(('P',0,(1,2),((3,4),(5,6))),('4',(0,3,4,5)),('5',(0,1,2,3,6)))
                print('weak control',rr,r0,'smooth',smooth_guard(vv,row),vv,flush=True)
    print('parameter fibres',tried,'rational weak quotient abscissae',nz,'ordinary weak controls',hits,flush=True)


if __name__=='__main__':
    main()
