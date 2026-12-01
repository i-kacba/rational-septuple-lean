"""All coordinatewise PGL2(Q) transformations of each stored plane closure, including swaps.
The projective binary discriminant of one projection is an invariant of the other coordinate action.
"""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import gcd,lcm
import sympy as sp
from cypari2 import Pari
from curve_symmetries import read,root,r,w

def projective_disc(par,P):
    t=par('disc_base');v=par.varhigher('disc_vertical',t)
    def dict_rows(terms):
        rows={}
        for (i,j),coef in terms: rows.setdefault(j,{})[i]=int(coef)
        return rows
    rows=dict_rows(P.terms()); a,b=P.degree_list()
    f=sum(par.Pol([row.get(i,0) for i in range(max(row),-1,-1)],t)*v**j for j,row in rows.items())
    d=par.poldisc(f,v); fac=par.factor(d)
    roots={}; misc=[]
    for g,e in zip(fac[0],fac[1]):
        if g.poldegree(t)==1: roots[Fraction(str(-g.polcoef(0,t)/g.polcoef(1,t)))]=int(e)
        else: misc.append((int(g.poldegree(t)),int(e)))
    inf=int((2*b-2)*a-d.poldegree(t))
    if inf: roots[None]=inf
    return roots, sorted(misc)

def triple_map(a,b):
    # Solve homogeneous linear equations for a,b,c,d, with primitive sign normalization.
    M=[]
    for x,y in zip(a,b):
        n,d=(x.numerator,x.denominator) if x is not None else (1,0)
        i,j=(y.numerator,y.denominator) if y is not None else (1,0)
        M.append([n*j,d*j,-n*i,-d*i])
    m,=sp.Matrix(M).nullspace(); mult=lcm(*(int(e.q) for e in m));
    v=[int(e*mult) for e in m];sgn=1 if next(e for e in v if e)>0 else -1
    return tuple(sgn*i//gcd(*v) for i in v)

def act(m,x):
    a,b,c,d=m;n,t=(x.numerator,x.denominator) if x is not None else (1,0)
    return Fraction(a*n+b*t,c*n+d*t) if c*n+d*t else None

def candidates(A,B):
    if A[1]!=B[1] or Counter(A[0].values())!=Counter(B[0].values()):return []
    a,b=A[0],B[0]
    if len(a)==2:
        assert A==B and A[1] and None in a and a[None]!=next(e for x,e in a.items() if x is not None)
        # Infinity and a finite point k are fixed. A finite-order rational affine map
        # has slope +1 or -1, since it permutes the full discriminant support faithfully.
        k=next(x for x in a if x is not None); h=2*k
        return [(1,0,0,1),(-h.denominator,h.numerator,0,h.denominator)]
    assert len(a)>=3
    chosen=sorted(a,key=lambda i:sum(v==a[i] for v in a.values()))[:3];out=[]
    for targets in product(*[[q for q in b if b[q]==a[x]] for x in chosen]):
        if len(set(targets))!=3:continue
        m=triple_map(chosen,targets)
        if all(b.get(act(m,x))==e for x,e in a.items()):out.append(m)
    return out

def transform_exact(P,m,n):
    # Integer homogeneous substitution using dense univariate arrays, one coordinate at a time.
    def binary(i,d,m):
        a,b,c,e=m;return sp.Poly((a*r+b)**i*(c*r+e)**(d-i),r).all_coeffs()[::-1]
    d,e=P.degree_list();A=[binary(i,d,m) for i in range(d+1)];B=[binary(j,e,n) for j in range(e+1)];
    tmp=[[0]*(e+1) for i in range(d+1)]
    for (i,j),c in P.terms():
        for k,v in enumerate(A[i]): tmp[k][j]+=c*v
    out=[[0]*(e+1) for i in range(d+1)]
    for i,row in enumerate(tmp):
        for j,c in enumerate(row):
            if c:
                for k,v in enumerate(B[j]):out[i][k]+=c*v
    return sp.Poly.from_dict({(i,j):c for i,row in enumerate(out) for j,c in enumerate(row) if c},(r,w))

def check(path,par):
    P=read(path);T=sp.Poly.from_dict({(j,i):c for (i,j),c in P.terms()},(r,w));
    D1,D2=projective_disc(par,P),projective_disc(par,T); hits=[]
    for swap in (False,True):
        if swap and P.degree(r)!=P.degree(w):continue
        d1,d2=(D2,D1) if swap else (D1,D2)
        for m,n in product(candidates(D1,d1),candidates(D2,d2)):
            if transform_exact(T if swap else P,m,n).monic()==P.monic(): hits.append((swap,m,n))
    return hits

if __name__=='__main__':
    par=Pari();par.allocatemem(96*1024**2,768*1024**2,silent=True);par.default('nbthreads',1)
    for path in sorted((*root.glob('closure_H27_*.txt'),*root.glob('closure_shared_*.txt'))):
        if '598_5x5' in path.name:continue
        print(path.name,check(path,par),flush=True)
