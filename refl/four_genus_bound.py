"""Count simple geometric branch values of a binary projection by modular interpolation."""
from math import gcd
import numpy as np
from flint import nmod_poly
from four_height import R,area_bound,fmpq_mpoly

def consecutive_interpolation(values,p):
    # Lagrange weights on 0,...,n are (-1)^(n-i)/(i! (n-i)!).
    # Combine weighted leaves with their opposite products (subproduct tree).
    n=len(values)-1;fac=[1]
    for i in range(1,n+1):fac.append(i*fac[-1]%p)
    inv=[0]*(n+1);inv[n]=pow(fac[n],-1,p)
    for i in range(n,0,-1):inv[i-1]=i*inv[i]%p
    nodes=[(nmod_poly([-i,1],p),nmod_poly([int(v)*inv[i]*inv[n-i]*(-1 if (n-i)%2 else 1)%p],p)) for i,v in enumerate(values)]
    while len(nodes)>1:
        next_level=[]
        for i in range(0,len(nodes)-1,2):
            a,u=nodes[i];b,v=nodes[i+1];next_level.append((a*b,u*b+v*a))
        if len(nodes)%2:next_level.append(nodes[-1])
        nodes=next_level
    return nodes[0][1]

def bound(s):
    f=fmpq_mpoly(s,R)
    dk,dr=map(int,f.degrees())
    if not min(dk,dr):return None
    # Degree of the binary discriminant is at most 2(dk-1)dr.
    n=2*(dk-1)*dr;p=65521
    if n<1:return None
    if n>=p:
        from sympy import nextprime
        p=int(nextprime(n))
    cf=np.zeros((dk+1,dr+1),dtype=np.int64)
    for (i,j),c in f.to_dict().items():cf[i,j]=int(c)%p
    def disc(row):
        g=nmod_poly(row.tolist(),p);e=g.degree()
        if e==dk:return int(g.discriminant())
        if e==dk-1:return int(g.discriminant()*g[e]**2)
        return 0
    values=[]
    for start in range(0,n+1,1024):
        rs=np.arange(start,min(start+1024,n+1),dtype=np.int64)
        rp=np.ones((dr+1,len(rs)),dtype=np.int64)
        for i in range(1,dr+1):rp[i]=rp[i-1]*rs%p
        values.extend(disc(row) for row in (cf@rp%p).T)
    G=consecutive_interpolation(values,p)
    if not G:return None
    simple=sum(h.degree() for h,m in G.factor_squarefree()[1] if m==1)
    # Every simple zero lifts at an unramified p-adic place. A simple zero
    # of the binary discriminant gives one simple ramification point.
    lo=max(0,(simple+3)//2-dk)
    return dict(low=lo,high=int(area_bound(f)),exact=lo==area_bound(f),
                abs_certificate=None,simple_branch_residue=[p,simple],ordinate_degree=dk)

def high_genus_bound(s):
    f=fmpq_mpoly(s,R)
    dk,dr=map(int,f.degrees())
    if max(dk,dr)<48:return
    result=bound(s)
    if not result:return
    if result["low"]<=3:
        k,r=R.gens()
        def pencils():
            yield 'r+k',f.compose(k,r-k)
            # Move the poles off the boundary singularities. The coordinate
            # inversions and the subsequent shear preserve the function field.
            shifted=f.compose(k+2,r+3)
            inverted=R.from_dict({(dk-i,dr-j):c for (i,j),c in shifted.to_dict().items()})
            yield '1/(k-2)+1/(r-3)',inverted.compose(k,r-k)
        for projection,curve in pencils():
            other=bound(str(curve))
            if other and other['low']>result['low']:
                result.update(low=other['low'],simple_branch_residue=other['simple_branch_residue'],
                              ordinate_degree=other['ordinate_degree'],projection=projection)
            if result['low']>3:break
    if result["low"]>3:
        assert result["low"]<=result["high"]
        result["exact"]=result["low"]==result["high"]
        return result

