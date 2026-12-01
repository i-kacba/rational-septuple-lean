"""Canonical plane quartic of the quotient by exchanging the two shared entries."""
from fractions import Fraction
from itertools import product
from math import gcd
import json
import sympy as sp
from flint import fmpz_mpoly_ctx,fmpz_mpoly
from cypari2 import Pari
from four_mark_omissions import ROOT, symmetric_plane, signed_plane

X,Y,Z=sp.symbols('X Y Z')
Q=(-X**4-2*X**3*Y+3*X**3*Z-X**2*Y**2+4*X**2*Y*Z-X**2*Z**2-2*X*Y**2*Z+14*X*Y*Z**2+12*X*Z**3+3*Y**3*Z+8*Y**2*Z**2-10*Y*Z**3-7*Z**4)

def check_map():
    plane=fmpz_mpoly_ctx.get(('t','B'));hom=fmpz_mpoly_ctx.get(('X','Y','Z'))
    parse=lambda f,ring:fmpz_mpoly(str(f).replace('**','^'),ring)
    equation,_,_=symmetric_plane();F=parse(equation,plane)
    coeffs=json.loads((ROOT/'disproof/four_mark_omission_map.json').read_text())
    xyz=[parse(f,plane) for f in coeffs['quartic_map']]
    assert len(xyz)==3 and not parse(Q,hom).compose(*xyz)%F
    mons=sorted(set.union(*(set(pol.to_dict()) for pol in xyz)))
    assert sp.Matrix([[int(pol[m]) for m in mons] for pol in xyz]).rank()==3
    assert all(pol.degrees()[1]<F.degrees()[1] for pol in xyz)

def smooth(p):
    for i, v in enumerate([X,Y,Z]):
        chart=dict.fromkeys((X,Y,Z)[:i],0);chart[v]=1
        g=sp.groebner([a.subs(chart) for a in [Q,*[Q.diff(t) for t in (X,Y,Z)]]],*( (X,Y,Z)[i+1:] or (v,)),modulus=p,order='grevlex')
        if g.polys[0].as_expr()!=1:return False
    return True

def sample_points(par,bound):
    y=par('y');q=par(str(Q).replace('**','^'));points=set()
    for z in range(bound+1):
        for x in range(-bound,bound+1):
            if gcd(x,z)!=1 or z==0 and x<0:continue
            f=q.subst('X',x).subst('Z',z).subst('Y',y)
            for b in par.nfroots(None,f):
                a=Fraction(str(b));points.add((x*a.denominator,a.numerator,z*a.denominator))
    if Q.subs({X:0,Y:1,Z:0})==0:points.add((0,1,0))
    return sorted(points)


def elliptic_map():
    from flint import fmpz_mpoly, fmpz_mpoly_ctx
    data = json.loads((ROOT/'disproof/four_mark_omission_map.json').read_text())
    ring = fmpz_mpoly_ctx.get(('r','v'))
    r,v = ring.gens()
    signed,_,_ = signed_plane()
    F = fmpz_mpoly(str(signed).replace('**','^'),ring)
    H = ring.from_dict({(i,j):h for i,j,h in data['differential']})
    U = r*r*v
    L = (1+r)**2
    T = U-L
    Bn = (U-1)*(v-1)*L-(U+v-2)*T
    t,B = sp.symbols('t B')
    coords = [sp.Poly(data['quartic_map'][i],t,B) for i in (0,2)]
    dt = max(h.degree(t) for h in coords)
    db = max(h.degree(B) for h in coords)
    def pullback(h):
        return sum(int(c)*T**(i+db-j)*L**(dt-i)*Bn**j for (i,j),c in h.terms())
    m,n = map(pullback,coords)
    common = m.gcd(n)
    m,n = m//common,n//common
    def derivative(h):
        return h.derivative('r')*F.derivative('v')-h.derivative('v')*F.derivative('r')
    Y = derivative(m)*n-derivative(n)*m
    assert Y and n and H and Y%F and n%F and H%F
    assert not (81*Y**2-4*H**2*(m-2*n)*(m**3-3*m*n**2-29*n**3))%F
    par = Pari()
    E = par.ellinit([0,1,0,-2,1])
    assert list(map(int,E.ellrank()[:2]))==[1,1] and E.elltors()[0]==3
    print('degree-three elliptic map verified, conductor',E.ellglobalred()[0],'rank 1, torsion 3',flush=True)

def rank_bound(par):
    from double_piezas_symmetry import frobenius
    points = [(-1,-4,1),(-1,-1,1),(-1,2,1),(1,-5,2),(1,1,2),(2,-1,1),(2,-1,4)]
    assert all(not Q.subs(dict(zip((X,Y,Z),pt))) for pt in points)
    chars = []
    for p,a,b in [(11,1,9),(11,4,7),(19,0,11),(43,23,16)]:
        assert smooth(p)
        values = [(a*x-y+b*z)*pow(z,-1,p)%p for x,y,z in points]
        assert all(values)
        row = sum(1<<i for i,v in enumerate(values[1:]) if pow(v*values[0],(p-1)//2,p)==p-1)
        chars.append(row)
    assert chars==[34,59,46,31]
    span={0}
    for a in chars:
        span |= {a^v for v in span}
    assert len(span)==16 and smooth(13)
    # Q(X,Y,0)=-X²(X+Y)², hence exactly two points at infinity over every odd extension.
    counts=[]
    x,y=map(par,('abscissa','ordinate'))
    f=par(str(Q.subs(Z,1)).replace('**','^')).subst('X',x).subst('Y',y)
    for degree in range(1,4):
        w=par.ffgen(13**degree);basis=[w**i for i in range(degree)]
        h=f*w**0
        counts.append(2+sum(len(par.polrootsmod(h.subst(x,sum(j*t for j,t in zip(co,basis))),w))
                            for co in product(range(13),repeat=degree)))
    chi=frobenius(par,13,[13**i+1-a for i,a in enumerate(counts,1)])
    assert counts==[25,193,2068] and chi.subst('x',1)==5381 and chi.polisirreducible()
    print('genus-three Jacobian simple; rank at least four',chars,'Frobenius',chi,flush=True)
if __name__=='__main__':
    check_map();elliptic_map();assert smooth(13)
    p=Pari();p.default('nbthreads',1)
    rank_bound(p)
    print('rational points, ruling height <= 25',sample_points(p,25),flush=True)
