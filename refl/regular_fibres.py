"""Simple-root certificates for the generic fixed-a and fixed-ratio pencils."""
from sympy import Rational, diff, gcd, Poly, symbols
z=symbols('z')
for name,a in [('fixed a',Rational(3,5)),('fixed a/b',2*z)]:
    t=a*z
    base=(1-z**2)*(1-a**2)*(1-t**2)
    S=(1-t**2)**2-4*(1-a**2)*(1-z**2)
    norm_H=(1+t)**2*(1-t**2)**2-4*(a+z)**2*(1-a**2)*(1-z**2)
    for f in (S,norm_H):
        assert gcd(f,diff(f,z))==1 and gcd(f,base)==1
    assert gcd(S,norm_H)==1
    degS,degH=[Poly(f,z).degree() for f in (S,norm_H)]
    print(name,'degrees',degS,degH,'squarefree, disjoint, avoid first-stage branch locus')
