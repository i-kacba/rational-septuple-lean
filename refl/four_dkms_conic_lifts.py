"""Search the elliptic square-ordinate cover of the rational DKMS conic."""
import json
from fractions import Fraction

import sympy as sp
from cypari2 import Pari

from four_expensive_mixed import build, decode
from four_low_queue import ROOT


ROW, FACTOR = '315,579,595,596', '6d49aa9aa78341fc'
H = 10**6


def main():
    s, r, U = sp.symbols('s r U')
    f = sp.sympify(build(ROW)['forms'][FACTOR].replace('^','**'))
    assert sp.discriminant(f,U).factor() == 8*r**5*(r+1)*(2*r+1)**2
    R = 2/(s*s-2)
    Q = s**4+2*s**3+2*s*s+4*s+4
    assert sp.cancel(f.subs({U:Q/4,r:R})) == 0
    # Off 2r+1=0 the inverse is rational and a required square U gives (2 sqrt(U))²=Q.
    inverse = (U*r*r - (3*r*r+3*r+1))/(r*(2*r+1))
    assert sp.cancel(inverse.subs({U:Q/4,r:R})-s) == 0
    for relation in ((inverse**2-2)*r-2, Q.subs(s,inverse)-4*U):
        numerator=sp.cancel(relation).as_numer_denom()[0]
        assert sp.Poly(numerator,U,r).rem(sp.Poly(f,U,r)).is_zero
    assert sp.factor(f.subs(r,sp.Rational(-1,2))) == (U-1)**2/16
    pari=Pari();poly=pari(str(Q).replace('s','x').replace('**','^'))
    E=pari.ellinit(pari.ellfromeqn(pari('y^2')-poly)).ellminimalmodel()[0]
    rank=list(map(int,E.ellrank()[:2]));assert rank==[1,1]
    points=[tuple(Fraction(str(q)) for q in point) for point in pari.hyperellratpoints(poly,[H,H])]
    pairs=set()
    for z,y in points:
        assert y*y==Q.subs(s,z) and max(abs(z.numerator),z.denominator)<=H
        r0=2/(z*z-2);u0=y*y/4
        if r0 not in (-1,0,1):pairs.add((r0,u0))
    trace=[h for r0,u0 in sorted(pairs) for h in decode(ROW,r0,u0)]
    out=dict(row=ROW,factor=FACTOR,coordinate='s=(U*r^2-3*r^2-3*r-1)/(r*(2*r+1))',height=H,
             curve=str(Q),jacobian=list(map(int,E[:5])),rank=rank,exceptions={'r=-1/2':'U=1, zero scale'},
             points=[list(map(str,p)) for p in points],pairs=[list(map(str,p)) for p in sorted(pairs)],trace=trace)
    (ROOT/ROW/'conic_elliptic_lifts.json').write_text(json.dumps(out,indent=2))
    print(len(points),'affine points,',len(pairs),'DKMS fibres,',len(trace),'decoded tuples')


if __name__=='__main__':main()
