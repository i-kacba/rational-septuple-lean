"""Evaluate the square classes of all physical edges on three projective residue coordinates."""
from functools import lru_cache
from itertools import combinations
from math import isqrt
import numpy as np
from flint import fmpz_mpoly_ctx
from four_physical_masks import powers

Z=fmpz_mpoly_ctx.get(('h','k','r'))

def square_class(poly):
    # All inputs have integral coefficients. Scaling by the square of a
    # common denominator would give the same condition.
    assert all(c.denominator==1 for c in poly.coeffs())
    z=Z.from_dict({ij:int(c) for ij,c in poly.to_dict().items()})
    scalar,factors=z.factor_squarefree()
    f=Z.constant(int(scalar))
    for g,m in factors:
        if m%2:f*=g
    if f.is_constant() and int(scalar)>=0 and isqrt(int(scalar))**2==int(scalar):return
    return f

def edge_classes(X,D,num,den):
    radicands=[D,*[D+x*y for x,y in combinations(X[1:7],2)]]
    if den is not None:radicands.extend(den*(den*D+num*x) for x in X[1:7])
    by={}
    for z in radicands:
        f=square_class(z)
        if f is not None:by[str(f)]=f
    return [f for f in sorted(by.values(),key=lambda g:len(g.coeffs()))]

def admissible(forms,hs,ks,rs,p):
    ok=np.ones(len(hs),dtype=bool)
    sq=np.zeros(p,dtype=bool);sq[np.arange(p)**2%p]=True
    for f in forms:
        indices=np.flatnonzero(ok)
        if not len(indices):break
        args=(hs[indices],ks[indices],rs[indices])
        ds=[int(n) for n in f.degrees()]
        co=f.to_dict()
        # Even multidegrees homogenize each radicand with a square denominator.
        # At a pole only the highest homogeneous term can survive.
        vals=np.zeros(len(indices),dtype=np.int64)
        mats=[powers(p,n+(n%2))[:n+1,arg] for n,arg in zip(ds,args)]
        for (i,j,k),c in co.items():
            vals+=(int(c)%p)*mats[0][i]*mats[1][j]*mats[2][k]
        ok[indices]=sq[vals%p]
    return ok

