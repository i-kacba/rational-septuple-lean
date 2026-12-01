"""Quotients of three strict double-Piezas factors, and Frobenius on a plane quartic."""
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys
import sympy as sp
from cypari2 import Pari

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'regconf'))
from superpositions_genus import analyze, u, z
from curve_symmetries import r, w, read

s,p,X,Y,Z = sp.symbols('s p X Y Z')

def swap_model():
    original = read(ROOT/'regconf/closure_H27_598_8x8.txt')
    reciprocal = sum(c*r**(8-i)*w**(8-j) for (i,j),c in original.terms())
    q, remainder, pairs = sp.symmetrize(reciprocal, [r,w], formal=True)
    assert remainder == 0
    q = q.subs({pairs[0][0]:s, pairs[1][0]:p})
    assert sp.expand(q.subs({s:r+w,p:r*w}) - reciprocal) == 0
    return original,q

def quartic(q):
    # Degree <=4, assigning weight 2 to p. Impose the six adjoint conditions.
    mons = [s**i*p**j for j in range(3) for i in range(5-2*j)]
    cubic = s**3-11*s**2+12*s-4
    root = -2*s**2+3*s-1
    def conditions(m):
        v = sp.Poly(sp.rem(m.subs(p,root),cubic,s),s)
        return [m.subs({s:-2,p:1}),(sp.diff(m,s)-sp.diff(m,p)).subs({s:-2,p:1}),
                m.subs({s:sp.Rational(1,3),p:sp.Rational(2,9)}),*[v.nth(i) for i in range(3)]]
    par=Pari()
    A=sp.Matrix([conditions(m) for m in mons]).T
    B=par.matrix(*A.shape,[par(str(c)) for c in A]).matkerint()
    forms=[sum(int(c)*m for c,m in zip(v,mons)) for v in B]
    tuples = list(combinations_with_replacement(range(3),4))
    polys=[sp.Poly(sp.rem(sp.prod(forms[i] for i in t).expand(),q,p),s,p) for t in tuples]
    supp=sorted(set(ij for v in polys for ij in v.monoms()))
    rel,=sp.Matrix([[v.coeff_monomial(ij) for ij in supp] for v in polys]).T.nullspace()
    h=sp.Poly(sum(c*sp.prod((X,Y,Z)[i] for i in t) for c,t in zip(rel,tuples)),X,Y,Z).clear_denoms()[1].primitive()[1].as_expr()
    a,k=sp.div(sp.expand(h.subs(dict(zip((X,Y,Z),forms)))),q,p)
    assert k==0
    return forms,h,sp.factor(a)

def smooth(h,prime):
    # Cover by the three standard projective charts, including geometric singularities.
    eq=[sp.diff(h,a) for a in (X,Y,Z)]+[h]
    for a in (X,Y,Z):
        var=[v for v in (X,Y,Z) if v!=a]
        if list(sp.groebner([f.subs(a,1) for f in eq],*var,modulus=prime))!=[1]:
            return False
    return True

def frobenius(h,prime):
    par=Pari();var=par.varhigher('quartic_y');counts=[]
    for d in (1,2,3):
        geom=par.ffgen(prime**d,'field_generator');one=geom**0
        field=[sum(c*geom**i for i,c in enumerate(v))+0*geom for v in product(range(prime),repeat=d)]
        def ps(hh,t):
            pol=sp.Poly(hh,X,Y)
            return sum(int(c)*t**i*var**j for (i,j),c in pol.terms())
        inf=ps(h.subs(Z,0),one)
        cnt=int(h.subs({X:0,Y:1,Z:0}))%prime==0
        cnt+=len(par.polrootsmod(inf,geom))
        F=sp.Poly(h.subs(Z,1),Y)
        rows=[[int(a) for a in sp.Poly(c,X).all_coeffs()] for c in F.all_coeffs()]
        for t in field:
            coef=[]
            for row in rows:
                v=0*t
                for a in row:
                    v=v*t+a
                coef.append(v)
            cnt+=len(par.polrootsmod(par.Pol(coef,var),geom))
        counts.append(cnt)
    n1,n2,n3=[prime**i+1-c for i,c in enumerate(counts,1)]
    a1=-n1;a2=(n1**2-n2)//2;a3=(-n1**3+3*n1*n2-2*n3)//6
    x=sp.symbols('x'); return counts, sp.factor(x**6+a1*x**5+a2*x**4+a3*x**3+prime*a2*x**2+prime**2*a1*x+prime**3)

if __name__=='__main__':
    _,q=swap_model(); forms,h,a=quartic(q)
    print('adjoints',forms,'quartic',h,'multiplier',a,flush=True)
    if '--genus' in sys.argv:
        analyze(q.subs({s:u,p:z}))
        for path in sorted((ROOT/'regconf').glob('closure_shared_596_*.txt')):
            P=read(path);assert all(i%2==0 for (i,j),c in P.terms())
            print(path.name,flush=True);analyze(sum(c*u**(i//2)*z**j for (i,j),c in P.terms()))
    if '--frobenius' in sys.argv:
        for prime in (3,5,7,11,13,17,19,23,29):
            if smooth(h,prime):
                counts,f=frobenius(h,prime); print(prime,counts,f,flush=True)
                if sp.Poly(f).is_irreducible: break
