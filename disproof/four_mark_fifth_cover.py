"""Square conditions on the common genus-two quotient of four singleton rows."""
from fractions import Fraction
from math import isqrt

import sympy as sp
from cypari2 import Pari

from exceptional_four_real import equations
from four_mark_fourth_and_fifth import signed_equation
from four_mark_omission_fifth import fifth_plane, hyperelliptic
from four_mark_priority import ROOT, REFL, read
from four_mark_factors import integral, toric_factors
from four_genus import get_genus


ROWS = {
    '315,316,569,595': (1,5,6), '315,316,578,595': (3,5,6),
    '315,567,597,610': (1,4,5), '315,579,595,612': (4,5,6),
}


def markings():
    for key,(a,b,c) in ROWS.items():
        others = set(range(1,7))
        omitted = others-{b,c}
        target = {tuple(sorted(others-{i})) for i in omitted}
        target.update((tuple(sorted({0}|omitted)),(0,a,b,c)))
        assert set(equations(tuple(map(int,key.split(',')))))=={('R',v) for v in target}


def square_part(p, f):
    """Return h and f/h², with all polynomial exponents in the latter in {0,1}."""
    h=p(1)
    for factor, exponent in zip(*p.factor(f)):
        h *= factor**(int(exponent)//2)
    return h, f/h**2


def sqrt_function(p, f):
    if not f:
        return p(0)
    h,unit = square_part(p,f)
    if unit.poldegree('z')>0:
        return None
    q=Fraction(str(unit))
    if q<0 or isqrt(q.numerator)**2!=q.numerator or isqrt(q.denominator)**2!=q.denominator:
        return None
    return h*p(isqrt(q.numerator))/isqrt(q.denominator)


def main():
    markings()
    p=Pari()
    p.default('nbthreads',1)
    p.allocatemem(128<<20,512<<20,silent=True)
    T,_,adj=hyperelliptic()
    rec=read(ROOT/'disproof/four_mark_fifth_cover.json')
    C=p(str(T).replace('u','y').replace('s','z'))
    assert p(rec['T'])==C and C.polisirreducible()
    t=p.Mod(p('y'),C/C.pollead('y'))
    B=p(rec['B']).subst('y',t)
    def evaluate(h,names):
        return sum(p(str(q))*t**i*B**j for (i,j),q in sp.Poly(h,*names).terms())
    assert evaluate(fifth_plane(),sp.symbols('t B'))==0
    H,D=[evaluate(h,sp.symbols('u z')) for h in adj]
    assert D and H==p('z')*D

    A=(t*t*B*B+(6*t+4)*B-(3+4*t))/(4*(t+1)**3)
    S=A-B
    E1=2*S-A
    E2=S*S-A*(12+4*t+6/t)-A*E1
    E3=A*S*(6*t+4)/t**2-A*E2
    disc=E1**2*E2**2-4*E2**3-4*E1**3*E3-27*E3**2+18*E1*E2*E3
    P=-2*(A+S)-4*A*t
    Q=(A+S)**2-4*(A+A*S+A*t)
    w=-(3+4*t)/t**2
    c=(1-w)**2
    d=4*S*(1-w)-4*S*(2+(6*t+4)/t**2)
    e=4*A*(11+4*t+6/t-w)
    Y=-(e-c*Q)/(d-c*P)
    assert not (Y**2+P*Y+Q) and not (c*Y**2+d*Y+e)
    squares=[A, t+1, disc, 1+E1+E2+E3, 1+Y, 1+Y*S/A+Y**2*t/A,
             1+Y*E1/A+Y**2*E2/A**2+Y**3*E3/A**3, 1+E2/A+E1*E3/A**2+E3**2/A**3]
    for v in squares:
        n=sqrt_function(p,v.norm())
        assert n
        for sign in (n,-n):
            h=sqrt_function(p,v.trace()+2*sign)
            if h:
                assert ((v+sign)/h)**2==v
                break
        else:
            raise ValueError('no square root on the quotient')
    _,norm=square_part(p,(S**2-4*t*A).norm())
    assert norm.poldegree('z')==10 and p.gcd(norm,norm.deriv('z')).poldegree('z')==0
    print('Eight exact square identities; norm of pair discriminant has squarefree degree 10.')

    key='315,579,595,612'
    plane,=signed_equation(4,4)
    form=read(REFL/'four_low_batch'/key/'dkms_model.json')['forms']['b3fe87ffd17ccf2c']
    from flint import fmpz_mpoly as poly
    assert plane==poly(form,plane.context())
    # t+1 = r² U/(1+r)², so t is nonconstant on this irreducible plane.
    f=p(form.replace('U','k'));k,r=p('k'),p('r')
    genus=get_genus(str(f))
    assert genus['exact'] and genus['low']==8 and genus['abs_certificate']
    for prime,ds in ((59,[1,1,6]),(73,[2,6])):
        assert integral(p,f,k,r,prime) or integral(p,f,r,k,prime)
        assert sorted(toric_factors(p,f,k,r,prime))==ds
    print('Signed genus eight, rational genus-two quotient, complementary simple sixfold.')


if __name__=='__main__':
    main()

