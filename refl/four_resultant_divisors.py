"""Deterministic degree and divisor bounds for the homogeneous h-resultant."""
from math import comb
from flint import fmpz_mpoly,fmpz_mpoly_ctx
import numpy as np

def minimum_assignment(a):
    # Hungarian algorithm on the square Sylvester weight matrix.
    n=len(a)
    u=[0]*(n+1);v=[0]*(n+1);p=[0]*(n+1);way=[0]*(n+1)
    for i in range(1,n+1):
        p[0]=i;j0=0;distance=[10**12]*(n+1);used=set()
        while True:
            used.add(j0);i0=p[j0];delta=10**12
            for j in range(1,n+1):
                if j in used:continue
                cur=int(a[i0-1,j-1])-u[i0]-v[j]
                if cur<distance[j]:distance[j]=cur;way[j]=j0
                if distance[j]<delta:delta=distance[j];j1=j
            for j in range(n+1):
                if j in used:u[p[j]]+=delta;v[j]-=delta
                else:distance[j]-=delta
            j0=j1
            if p[j0]==0:break
        while j0:
            previous=way[j0];p[j0]=p[previous];j0=previous
    objective=sum(u[1:])+sum(v[1:])
    assert objective==-v[0]==sum(int(a[p[j]-1,j-1]) for j in range(1,n+1))
    assert all(u[i+1]+v[j+1]<=int(a[i,j]) for i in range(n) for j in range(n))
    return objective

C=fmpz_mpoly_ctx.get(('k','r'))
k,r=C.gens()
def order(f,g):
    v=0
    while f:
        q,rem=divmod(f,g)
        if rem:break
        v+=1;f=q
    return v
def mixed(a,b):
    m=len(a)-1;n=len(b)-1
    z=np.full((m+n,m+n),10**7,dtype=np.int64)
    for i in range(n):z[i,i:i+m+1]=a
    for i in range(m):z[n+i,i:i+n+1]=b
    return minimum_assignment(z)
def weight(cs,func):return mixed(*[[func(v) if v else 10**7 for v in side] for side in cs])
def estimates(cs,dkms=False):
    dx,dy=[-weight(cs,lambda f:-int(f.degrees()[j])) for j in (0,1)]
    gs=[k,k-1,r,r+1,r-1,2*r-1,r-2,1+(r*r-1)*k,(r-1)**2*k+2*r-1,(r*r-1)*(r-1)**2*k-(2*r-1),(r*r-1)*(r-1)**2*k*k-(2*r-1),r*r-r+1,r*r+r-1,r*r-3*r+1,r*r-2*r-1]
    if dkms:gs.extend([r*r*k-1,r*r*k-(r+1)**2])
    result=[]
    for g in gs:
        for q,_ in g.factor()[1]:
            if any(q==f for f,n in result):continue
            val=weight(cs,lambda f:order(f,q))
            if val:result.append((q,val))
    return (dx,dy),result

def translated_dkms_divisors(cs,divs):
    # Translation in the eliminated ordinate preserves the Sylvester resultant.
    # At a zero scale the exterior can coincide with a base entry, creating
    # substantial valuations invisible in the original coefficient matrix.
    B=(r+1)**2
    p,q,z=r*r*k-1,k-1,r*r*k-B
    values={str(g):n for g,n in divs}
    for shift,guards in ((p*z,(k,q,r)), (q*z,(p,)), (-(2*r+1)*(r*r-1),(r+1,))):
        powers=[C.constant(1)]
        for _ in range(max(map(len,cs))-1):powers.append(powers[-1]*shift)
        shifted=[[sum((comb(i,j)*v*powers[i-j] for i,v in enumerate(side) if i>=j),start=C.constant(0))
                  for j in range(len(side))] for side in cs]
        for g in guards:
            n=weight(shifted,lambda f:order(f,g));values[str(g)]=max(n,values.get(str(g),0))
    return [(fmpz_mpoly(s,C),n) for s,n in values.items() if n]

def centre_bound(cs,g,centres):
    # Over the DVR at g, the order of the homogeneous resultant is the
    # intersection number of the two divisors on the projective h-line.
    # Distinct centres in the special fibre contribute separately. At a
    # smooth ambient point the intersection length is at least the product
    # of the orders in the maximal ideal (g, h - numerator/denominator).
    # Every denominator below is a unit at its indicated vertical divisor.
    assert all((a*d-b*c)%g for i,(a,b) in enumerate(centres) for c,d in centres[i+1:])
    assert all(C.constant(d)%g if isinstance(d,int) else d%g for _,d in centres)
    assert all(any(v%g for v in side) for side in cs)
    total=0
    for numerator,denominator in centres:
        orders=[]
        for side in cs:
            degree=len(side)-1
            coeff=[v*denominator**(degree-j) for j,v in enumerate(side)]
            multiplicity=degree+1
            for i in range(degree+1):
                if i>=multiplicity:break
                shifted=C.constant(0)
                for j in range(degree,i-1,-1):
                    shifted=shifted*numerator+comb(j,i)*coeff[j]
                if shifted:multiplicity=min(multiplicity,i+order(shifted,g))
            orders.append(multiplicity)
        total+=orders[0]*orders[1]
    return total

def piezas_boundary_divisors(cs,divs):
    values={str(g):n for g,n in divs}
    for g,centres in ((k,[(2*r-1,r-1),(1-2*r,r-1)]),
                      (k-1,[(r*r,r-1),(-r*r,r-1)]),
                      (r,[(k-1,1),(1-k,1)])):
        total=centre_bound(cs,g,centres)
        values[str(g)]=max(total,values.get(str(g),0))
    return [(fmpz_mpoly(s,C),n) for s,n in values.items() if n]

def piezas_degree_bounds(cs,degree):
    # Write z=1/k (respectively 1/r), h=T/z. The two rescaled forms
    # z^b F(T/z,1/z) have integral z-coefficients and at least one unit.
    # Their resultant is z^(b0*n+b1*m-m*n) times the original at 1/z.
    result=[]
    for axis,g,centre in ((0,k,r+1),(1,r,k)):
        scaled=[];powers=[]
        for side in cs:
            b=max(i+v.degrees()[axis] for i,v in enumerate(side) if v)
            powers.append(b);scaled.append([])
            for i,v in enumerate(side):
                scaled[-1].append(C.from_dict({ex[:axis]+(b-i-ex[axis],)+ex[axis+1:]:c for ex,c in v.to_dict().items()}))
        m,n=[len(side)-1 for side in cs]
        valuation=centre_bound(scaled,g,[(centre,1),(-centre,1)])
        result.append(int(min(degree[axis],powers[0]*n+powers[1]*m-m*n-valuation)))
    return tuple(result)
