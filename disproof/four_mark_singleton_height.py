"""Bound the height of the first smooth ruling only. Check both rulings at infinity and all inverse images."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from flint import fmpz_poly
from sympy import primerange
from four_mark_singleton_discriminant import DATA, F, parse, p, x, y
from four_mark_singleton_rank import BICUBIC

BOUND = 10000
COEFF = [[int(BICUBIC.coeff_monomial((i,j))) for j in range(4)] for i in range(4)]

def fibre(a,b):
    weights = (b**3, a*b*b, a*a*b, a**3)
    return [sum(c*v for c,v in zip(col,weights)) for col in zip(*COEFF)]

def points(bound):
    # A missing projective ordinate modulo p excludes the entire abscissa class.
    bad = []
    for prime in primerange(5,150):
        missing = []
        for a in range(prime):
            c,b,d,e = fibre(a,1)
            if e%prime and all((c+y*(b+y*(d+y*e)))%prime for y in range(prime)):
                missing.append(a)
        bad.append((prime,missing))
    found = []
    for b in range(bound+1):
        if b:
            allowed = bytearray(b'\x01')*(2*bound+1)
            for prime,missing in bad:
                if b%prime:
                    for m in missing:
                        start = (m*b+bound)%prime
                        allowed[start::prime] = bytes(1+(2*bound-start)//prime)
            numerators = (i-bound for i,v in enumerate(allowed) if v)
        else:
            numerators = (1,)
        for a in numerators:
            if gcd(a,b)!=1: continue
            h = fmpz_poly(fibre(a,b))
            assert h
            if h.degree()<3: found.append([a,b,1,0])
            for q,_ in h.factor()[1]:
                if q.degree()==1:
                    v=Fraction(-int(q[0]),int(q[1]))
                    found.append([a,b,v.numerator,v.denominator])
    return sorted(found)

def ruling_values(pt):
    a,b,c,d=pt
    # Change charts before Newton iteration. Homogenize numerator and denominator
    # to the same bidegree so their quotient also specializes at infinity.
    def chart(poly,dx,dy):
        return sum(poly.polcoef(j,y).polcoef(i,x)*x**(dx-i if not b else i)*y**(dy-j if not d else j)
                   for i,j in product(range(dx+1),range(dy+1)))
    f=chart(F,3,3)
    local=p.varlower('singleton_height_local')
    T=p.Ser(local,local,40)
    xx=p(a)/b if b else p(0)
    yy=p(c)/d if d else p(0)
    def ev(z):return z.substvec([x,y],[xx,yy])
    swap=ev(f.deriv(y))==0
    xx+=0*T if swap else T
    yy+=T if swap else 0*T
    for _ in range(7):
        step=ev(f)/ev(f.deriv(x if swap else y))
        if swap:xx-=step
        else:yy-=step
    assert ev(f)==0
    def val(name):
        z=[parse(v) for v in DATA['inverse'][name]]
        dx,dy=[max(int(q.poldegree(v)) for q in z) for v in (x,y)]
        h,g=[ev(chart(q,dx,dy)) for q in z]
        s=h/g
        return None if s.valuation(local)<0 else Fraction(str(s.polcoef(0,local)))
    return val('U'),val('r')

def guard(u,r):
    if u is None or r is None or r in (0,-1,1,-2,Fraction(-1,2)):return 'parameter guard'
    bonds=(u,u*r*r,u*r*r/(1+r)**2)
    if 0 in bonds or 1 in bonds or len(set(bonds))<3:return 'bond guard'
    t=r*r*u-1
    if t*((2*r+1)**2*t-3*r*(r+2)*(r*r-1))<0:return 'negative discriminant'
    return 'unresolved'

def singular_images():
    k,r=p('k'),p('r')
    original=p(DATA['plane'])
    deriv=original.deriv(k)
    roots=p.nfroots(None,original.poldisc(k))
    found=[]
    for q in roots:
        h=p.gcd(original.subst(r,q),p.gcd(deriv.subst(r,q),original.deriv(r).subst(r,q)))
        assert h
        found += [(Fraction(str(v)),Fraction(str(q))) for v in p.nfroots(None,h)]
    assert all(guard(u,r) in ('parameter guard','bond guard') for u,r in found)
    return found

if __name__=='__main__':
    found=points(BOUND)
    print('H(x) <=',BOUND,'rational ruling pairs',len(found),found,flush=True)
    stats=Counter(guard(*ruling_values(pt)) for pt in found)
    print('Ordinary-lift tests',dict(stats),'affine rational singular images',singular_images(),flush=True)
    assert found==sorted(DATA['points']) and not stats['unresolved']
