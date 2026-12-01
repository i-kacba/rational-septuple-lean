"""Reproduce the genus-four model, its four independent divisor classes and rational torsion."""
from fractions import Fraction
from itertools import product
from math import gcd,lcm
from pathlib import Path
import sympy as sp
from flint import fmpq_mpoly_ctx,fmpq_mpoly,nmod_poly,nmod_mat
from cypari2 import Pari
from four_mark_priority import ROOT,read
import trigonal_coleman as tc

DATA=read(ROOT/'disproof/four_mark_singleton_quartic.json')
X,Y=sp.symbols('x y')
BICUBIC=sp.Poly(DATA['reduced'],X,Y)
POINTS=DATA['points']

def check_model():
    plane=fmpq_mpoly_ctx.get(('k','r'));k,r=plane.gens()
    F=fmpq_mpoly(DATA['plane'],plane)
    expected=read(ROOT/'refl/four_low_batch/315,579,595,610/dkms_model.json')['forms']['63072dafea51406c']
    assert F==fmpq_mpoly(expected.replace('U','k'),plane)
    g=[fmpq_mpoly(s,plane) for s in DATA['adjoints']]
    inverse=sp.Matrix(DATA['inverse']['N']).inv()
    inverse=inverse*lcm(*(v.q for v in inverse))
    sections=[sum(int(c)*v for c,v in zip(row,g)) for row in inverse.tolist()]
    def ratio(a,b):
        d=a.gcd(b);return a/d,b/d
    x,a=ratio(sections[1],sections[3]);y,b=ratio(sections[2],sections[3])
    def pull(pol,degree):
        m,n=degree
        return sum(int(c)*x**i*a**(m-i)*y**j*b**(n-j) for (i,j),c in pol.terms())
    assert a%F and b%F and not pull(BICUBIC,(3,3))%F
    for name,value in [('U',k),('r',r)]:
        num,den=[sp.Poly(v,X,Y) for v in DATA['inverse'][name]]
        degree=tuple(map(max,zip(num.degree_list(),den.degree_list())))
        A,B=pull(num,degree),pull(den,degree)
        assert B%F and not (A-value*B)%F
    for a,b,c,d in POINTS:
        assert sum(int(v)*a**i*b**(3-i)*c**j*d**(3-j) for (i,j),v in BICUBIC.terms())==0

def first_order():
    tc.CURVE={k:int(v) for k,v in BICUBIC.as_dict().items()}
    tc.POINTS=[(Fraction(a,b) if b else None,Fraction(c,d) if d else None) for a,b,c,d in POINTS]
    for ix,iy in product(range(2),repeat=2):
        f=sum(int(v)*X**(3-i if ix else i)*Y**(3-j if iy else j) for (i,j),v in BICUBIC.terms())
        assert sp.groebner([f,sp.diff(f,X),sp.diff(f,Y)],X,Y,modulus=7).polys[0].as_expr()==1
    cuts=DATA['sections']
    tangent=[]
    for rec in cuts:
        tr=[sum(col)%7 for col in zip(*(tc.residue(7,i,m,1,1,rec['coeff'],1) for i,m in rec['orders']))]
        assert tr==rec['vector'];tangent.append(tr)
    assert int(nmod_mat(tangent,7).det())==4
    # Independently compute the connecting map with O_C(4,4).
    orders=[dict(row['orders']) for row in cuts]
    vals,defects=[],[]
    for idx in sorted(set.union(*(set(co) for co in orders))):
        ms=[co.get(idx,0) for co in orders];m=sum(ms);local,_=tc.chart(7,idx,m+4,1)
        ss=[sum(a*local(1,1,k,j) for a,(k,j) in zip(row['coeff'],product(range(2),repeat=2))) for row in cuts]
        errors=[]
        for j,(s,d) in enumerate(zip(ss,ms)):
            assert int(s[d])%7 and all(int(s[v])%7==0 for v in range(d))
            g=nmod_poly([int(s[v])//7 for v in range(d)],7)
            for k,other in enumerate(ss):
                if k!=j:g*=nmod_poly(list(map(int,other.coeffs())),7)
            errors.append(g)
        mons=[local(4,4,k,j) for k,j in product(range(5),repeat=2)]
        vals.extend([[int(z[v])%7 for z in mons] for v in range(m)])
        defects.extend([[int(z[v])%7 for z in errors] for v in range(m)])
    assert nmod_mat(vals,7).rank()==20 and nmod_mat([a+b for a,b in zip(vals,defects)],7).rank()==24
    print('First-order ranks 20 and 24. Independent log determinant 4 modulo 7.')

def relations():
    # A characteristic-zero section with the indicated special zeros at 7
    # need not have these zeros over Q. Use exact local expansions instead.
    from flint import fmpq_poly
    rel=[]
    for point in POINTS:
        a,b,c,d=point;ix=int(not b);iy=int(not d);n=8
        F=sp.Poly(sum(int(v)*X**(3-i if ix else i)*Y**(3-j if iy else j) for (i,j),v in BICUBIC.terms()),X,Y)
        x=fmpq_poly([a])/b if b else fmpq_poly([])
        y=fmpq_poly([c])/d if d else fmpq_poly([])
        def ev(f):return sum(int(c)*x**i*y**j for (i,j),c in f.terms()).truncate(n)
        swap=not ev(F.diff(Y))[0]
        if swap:y+=fmpq_poly([0,1])
        else:x+=fmpq_poly([0,1])
        for _ in range(4):
            h=ev(F.diff(X if swap else Y));v=fmpq_poly([1])/h[0]
            for _ in range(3):v=(v*(2-h*v)).truncate(n)
            step=(ev(F)*v).truncate(n)
            if swap:x-=step
            else:y-=step
        assert not ev(F)
        col=[]
        for m,n0,co,orders in DATA['ruling_relations']:
            g=sum(q*x**(m-i if ix else i)*y**(n0-j if iy else j) for q,(i,j) in zip(co,product(range(m+1),range(n0+1))))
            col.append(next(i for i in range(8) if g[i]))
        rel.append(col)
    M=sp.Matrix(rel).T
    for j,(m,n,co,orders) in enumerate(DATA['ruling_relations']):
        assert list(M.row(j))==orders and sum(orders)==3*(m+n)
    A=M.row_join(sp.Matrix([[-m,-n] for m,n,_,_ in DATA['ruling_relations']]))
    assert A.rank()==12
    print('Twelve independent relations on the fifteen points and two rulings.')

def torsion():
    p=Pari();p.default('nbthreads',1)
    x,y=p('y'),p('x');F=sum(int(c)*x**i*y**j for (i,j),c in BICUBIC.terms())
    orders=[]
    for q,counts in ((5,[14,34,122,594]),(29,[38,816,24020,706716])):
        d=F.poldisc(y)*p.Mod(1,q)
        assert d.poldegree(x)==12 and p.gcd(d,d.deriv(x)).poldegree(x)==0
        for n in range(1,5):
            w=p.ffgen(q**n,'a');ff=F*w**0;vs=[w**i for i in range(n)]
            def cnt(g):return int(g.poldegree(y)<3)+len(p.polrootsmod(g,w))
            assert cnt(ff.polcoef(3,x))+sum(cnt(ff.subst(x,sum(c*v for c,v in zip(cs,vs)))) for cs in product(range(q),repeat=n))==counts[n-1]
        s=[q**(i+1)+1-b for i,b in enumerate(counts)];a=[1]
        for j in range(1,5):
            h=-sum(a[j-i]*s[i-1] for i in range(1,j+1));assert not h%j;a.append(h//j)
        orders.append(sum(a+[a[j]*q**(4-j) for j in range(3,-1,-1)]))
    assert orders==[3554,912851] and gcd(*orders)==1
    print('Good reductions at 5 and 29. Jacobian orders',orders)

if __name__=='__main__':check_model();first_order();relations();torsion()

