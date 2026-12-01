from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

import sympy as s
from cypari2 import Pari

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scout_formulas import check, regular_fourths, regular_fifths

l,S,k=s.symbols('l S k')
r=(3*l*l+1)/(2*(l*l-1))
C=l*(l*l+3)/(l*l-1)
A=r*r-1
B1=S*S-4*A
B2=r*r*(S+C)**2-C*(S+C)+1
Dminus=(l*l-1)*((5*l*l-1)/(2*(l*l-1)))-2*l*l # overwritten with literal below
Dminus=l*l*(r-1)-(r+1)
Dplus=l*l*(2*r-1)**2*(r+1)-(2*r+1)**2*(r-1)
def fifths(r0,L,S0):
    dm=L*L*(r0-1)-(r0+1)
    dp=L*L*(2*r0-1)**2*(r0+1)-(2*r0+1)**2*(r0-1)
    m=4*L*(L*S0+L*L*(r0-1)+(r0+1))/dm**2
    p=4*L*(4*r0*r0-1)*(L*(4*r0*r0-1)*S0+L*L*(2*r0-1)**2*(r0+1)+(2*r0+1)**2*(r0-1))/dp**2
    return m,p


def squarefree_poly(expr,z):
    numerator, denominator = s.fraction(s.cancel(expr))
    constant, factors = s.factor_list(numerator*denominator,z)
    return s.factor(constant * s.prod(f for f,e in factors if e%2))


def branch_data():
    m,p=fifths(r,l,S)
    exprs=[B1,B2,1+(S+C)*p,1+m*p]
    pols=[s.Poly(s.fraction(s.cancel(v))[0],S) for v in exprs]
    factors=[]
    for i,p0 in enumerate(pols):
        factor=s.factor(p0.LC()*p0.discriminant())
        print('exception for',i, factor)
        factors.append(s.fraction(factor)[0])
    for (i,p0),(j,q0) in combinations(enumerate(pols),2):
        factor=s.factor(p0.resultant(q0))
        print('overlap',i,j, factor)
        factors.append(s.fraction(factor)[0])
    cand=sorted(set(a for v in factors for a in s.polys.polytools.ground_roots(v,l)))
    print('rational exceptional parameters',cand)
    for t in cand+[s.Rational(-2)]:
        if t in [0,1,-1] or not all(s.fraction(s.cancel(v))[1].subs(l,t)!=0 for v in exprs):
            continue
        print('special',t,[s.factor(v.subs(l,t)) for v in exprs])
    return exprs


def section_data():
    a = (5*l**2-1)*(l**8-42*l**6-80*l**4-6*l**2-1)/(4*l*(l**2-1)*(29*l**6+53*l**4-17*l**2-1))
    b = l*(l**2+3)*(29*l**6+53*l**4-17*l**2-1)/((l**2-1)*(l**8-42*l**6-80*l**4-6*l**2-1))
    c=s.cancel(a+b+C)
    m,p=[s.cancel(x) for x in fifths(r,l,a+b)]
    assert s.cancel(a*b-A)==0
    h=5*l**4+10*l**2+1
    extra=[]
    for rad in (1+c*m,1+c*p,1+m*p,1+a*c,1+b*c):
        odd=squarefree_poly(rad,l)
        extra.append(odd)
        print('section',s.degree(odd,l),odd)
    P,Q=extra[1:3]
    for i in range(1,8):
        f=squarefree_poly(s.prod(a for j,a in enumerate([h,P,Q]) if i&(1<<j)),l)
        print('section char', i, s.degree(f,l), (s.degree(f,l)-1)//2)


if __name__ == '__main__':
    branch_data()
    section_data()
