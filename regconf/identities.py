"""Symbolic checks for the anchored formulas and exact PARI certificates used in the report."""
from fractions import Fraction as F
from itertools import combinations, product

from cypari2 import Pari
import sympy as s

from cross_search import square


def r4(a, b, c, d):
    return (a+b-c-d)**2 - 4*(1+a*b)*(1+c*d)


def r5(a, b, c, d, e):
    return (a*b*c*d*e + 2*a*b*c + a+b+c-d-e)**2 - 4*(1+a*b)*(1+a*c)*(1+b*c)*(1+d*e)


def verify_square_classes():
    a,b,c,d,e = s.symbols('a b c d e')
    assert s.expand(s.discriminant(r4(a,b,c,d),d) - 16*(1+a*b)*(1+a*c)*(1+b*c)) == 0
    assert s.expand(s.discriminant(r5(a,b,c,d,e),e) -
                    16*s.prod(1+x*y for x,y in combinations((a,b,c,d),2))) == 0


def verify_anchored_identities():
    a,u,v,w = s.symbols('a u v w')
    x = lambda z: (a*a*z*z-1)/(a*(1+z*z))
    chi = lambda z: 1+z*z
    a_alt = -1/a
    xu, xv, xw = x(u), x(v), x(w)
    D = 1+a*a
    assert s.cancel(1+a*xu-D*u*u/chi(u)) == 0
    assert s.cancel(1+a_alt*xu-D/(a*a*chi(u))) == 0
    assert s.cancel(1+xu*xv-D*chi(a*u*v)/(a*a*chi(u)*chi(v))) == 0
    assert s.cancel(xu+x(1/u)-a+1/a) == 0
    assert s.cancel(r5(a,a_alt,xu,xv,xw) - (xu+xv+xw+xu*xv*xw-a+1/a)**2) == 0
    assert s.cancel(xu+xv+xw+xu*xv*xw-a+1/a -
                    D**2*(a*a*(u*v*w)**2-1)/(a**3*chi(u)*chi(v)*chi(w))) == 0
    y,z,h = xu,xv,x(1/(a*u*v))
    p, A, B = y*z*h, y*z+y*h+z*h, y*z*h*(y+z+h)
    order_three = (3+2*A+B)**2-4*(A+3)*(1+A+B+p*p)
    T = lambda q: q/(1+q*q)
    factors = s.prod(T(u)+sgn*T(v)+sg2*T(1/(a*u*v)) for sgn,sg2 in product((-1,1),repeat=2))
    assert s.factor(order_three) == s.factor(D**4*factors/a**4)


def verify_small_curves():
    pari=Pari()
    for coeffs, nonzero in [([0,-1,0,1,0], {F(1)}), ([0,0,0,4,0], {F(2)})]:
        ec=pari.ellinit(coeffs)
        rank=pari.ellrank(ec)
        torsion=pari.elltors(ec)
        assert tuple(map(int,rank[:2])) == (0,0) and int(torsion[0]) == 4
        generator=torsion[2][0]
        finite={F(str(pari.ellmul(ec,generator,k)[0])) for k in range(1,4)}
        assert finite == nonzero | {F(0)}
        print('rank 0', coeffs, 'torsion abscissae', sorted(finite))


def verify_counterexample():
    a,b,c,d=F(3,4), F(-4,3), F(608,867), F(-1485,1156)
    assert all(square(1+x*y) for x,y in combinations((a,b,c,d),2))
    roots=sorted((-a*c, -a*d, -c*d))
    assert not square(roots[-1]-roots[-2])
    print('Fact 4 counterexample verified', [str(a),str(b),str(c),str(d)])


def verify_34220033_mod79():
    from row_34220033 import P,d,q
    p=79
    xs=[13,28,38,78,48,15,58]
    supports='abcd abfg acfg adef adeg bcde'.split()
    assert int(P.subs({d:15,q:60})) % p == 0
    assert int(s.diff(P,q).subs({d:15,q:60})) % p == 73
    for block in supports:
        assert r4(*(xs['abcdefg'.index(c)] for c in block)) % p == 0
    residues={i*i%p for i in range(1,p)}
    assert all((1+x*y)%p in residues for x,y in combinations(xs,2))
    print('Verified ordinary rooted mod-79 sample for 34220033', xs)


if __name__ == '__main__':
    verify_square_classes()
    verify_anchored_identities()
    verify_small_curves()
    verify_counterexample()
    verify_34220033_mod79()
