"""Classify restrictions to smooth conics through at least five arrangement vertices."""
from itertools import combinations
from collections import Counter
from math import gcd
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix
from regular_lines import cross,forms

def quadrow(v):
    x,y,z=v;return (x*x,x*y,y*y,x*z,y*z,z*z)

def dot(u,v):return sum(a*b for a,b in zip(u,v))

def grad(Q,v):
    A,B,C,D,E,F=Q;x,y,z=v;return (2*A*x+B*y+D*z,B*x+2*C*y+E*z,D*x+E*y+2*F*z)

def rank(masks):
    basis={}
    for m in masks:
        while m:
            bit=m.bit_length()
            if bit not in basis:
                basis[bit]=m;break
            m^=basis[bit]
    return len(basis)

def count(Q,vertices):
    on=[v for v in vertices if not dot(Q,quadrow(v))]; masks={v:0 for v in on}; extra=[]
    for L,M in forms.items():
        pts=[v for v in on if not dot(L,v)]; deg=0
        for v in pts:
            tangent=cross(grad(Q,v),L) is None
            if not tangent:masks[v]^=M
            deg+=1+tangent
        if deg==1:extra.append(M)
        if deg==0:
            axis=next(q for q in ((0,0,1),(0,1,0),(1,0,0)) if cross(L,q))
            v=cross(L,axis);w=cross(L,v)
            discr=dot(grad(Q,v),w)**2-4*dot(Q,quadrow(v))*dot(Q,quadrow(w))
            if discr:extra.extend([M,M])
    masks=[v for v in [*masks.values(),*extra] if v];r=len(masks);k=rank(masks)
    return r,k,1+2**(k-2)*(r-4)

if __name__=='__main__':
    vertices=sorted({cross(a,b) for a,b in combinations(forms,2)}); unique=set();dist=Counter()
    for subset in combinations(vertices,5):
        mat=DomainMatrix.from_Matrix(Matrix([quadrow(v) for v in subset]));ker=mat.nullspace()
        if ker.shape[0]!=1:continue
        row=list(map(int,ker.to_Matrix()));fac=gcd(*row);sgn=next(i for i in row if i)>0
        Q=tuple((1 if sgn else -1)*i//fac for i in row)
        if Q in unique: continue
        A,B,C,D,E,F=Q
        if not (4*A*C*F+B*D*E-A*E*E-C*D*D-F*B*B):continue
        unique.add(Q);r,k,g=count(Q,vertices);dist[g]+=1
        if g<=5: print('low',Q,r,k,g)
    print('smooth conics uniquely specified by five vertices',len(unique),'genus distribution',sorted(dist.items()))
