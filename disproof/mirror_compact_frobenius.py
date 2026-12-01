"""Certified divisors of Cartier polynomials for the large compact mirror projections."""
import sys
import numpy as np
from mirror_unanchored_factors import factors,ROOT,json
from mirror_scan import toric_basis, packed_operations, branch_lengths, Pari

def field_degree(par,F,x,y,p):
    # A geometric component orbit divides both plane degrees and the degrees
    # of all smooth closed points. A gcd of one proves absolute irreducibility.
    from math import gcd
    bound=gcd(int(F.poldegree(x)),int(F.poldegree(y)))
    dx,dy=F.deriv(x),F.deriv(y)
    for a in range(p):
        fiber=F.subst(x,a)
        if not fiber:continue
        for h in par.factor(fiber)[0]:
            if (dx.subst(x,a)%h) or (dy.subst(x,a)%h):
                bound=gcd(bound,int(h.poldegree()))
            if bound==1:return bound
    return bound

def cyclic(par,h,x,y,p):
    terms={tuple(map(int,ij)):int(c) for ij,c in h.terms()};a,b=map(int,h.degrees());basis=toric_basis(terms)
    if not basis:return [],0
    stride=a*(p-1)+1; packed=[0]*(a+stride*b+1)
    for (i,j),v in terms.items():packed[i+stride*j]=v
    conv,power=packed_operations(par);raw=np.asarray(power(conv(par.Polrev(packed,par('z')),p),p-1,p).python())
    I,J=np.asarray(basis,dtype=np.int64).T;n=len(I);M=np.empty((n,n),dtype=np.float64)
    for k,(i,j) in enumerate(basis):
        s,t=p*I-i,p*J-j;d=1+s+stride*t;ok=(s>=0)&(s<stride)&(t>=0)&(t<=b*(p-1))&(d<len(raw))
        M[:,k]=np.where(ok,raw[np.clip(d,0,len(raw)-1)],0)
    # Matrix-vector products of residues are exactly representable even in binary64.
    assert n*(p-1)**2<2**53
    import flint
    rng=np.random.default_rng(20261130); v=rng.integers(p,size=n).astype(float)
    vectors=[]; end=min(128,n+1)
    while True:
        while len(vectors)<end:
            vectors.append(v);v=(M@v)%p
        # Use the first linear dependence of the Krylov vectors. A nonzero
        # full-size minor certifies the lower bound, and the final vector
        # identity certifies the upper bound even at a singular plane point.
        K=np.stack(vectors,axis=1).astype(np.int64)
        small=rng.choice(n,size=min(n,2*end+16),replace=False); T=K[small,:]
        Ty=flint.nmod_mat(T.shape[0],end,T.ravel().tolist(),p)
        _,rank=Ty.rref(inplace=True)
        if rank<end:
            # Zero rows are common on singular models, so select independent
            # model rows via the transpose before solving for the recurrence.
            full=flint.nmod_mat(end,n,K.T.ravel().tolist(),p);R,d=full.rref(inplace=True)
            if d<end:
                indices=[];c0=0
                for r in range(d):
                    while not R[r,c0]:c0+=1
                    indices.append(c0);c0+=1
                A=K[indices,:d]; w=K[indices,d]
                Q=flint.nmod_mat(d,d,A.ravel().tolist(),p)
                coeff=Q.solve(flint.nmod_mat(d,1,(-w%p).tolist(),p))
                c=[int(coeff[j,0]) for j in range(d)]+[1]
                assert np.all((K[:,:d+1]@c)%p==0)
                break
        end=min(end*2,n+1)
    F=par(str(h));lens=branch_lengths(par,F,x,y,p);chi=par.Polrev(c)*par.Mod(1,p);large=[]
    for q,e in zip(*par.factor(chi)):
        if not q.polcoef(0):continue
        root=par.Mod(q.variable(),q)
        if not any(root**k==1 for k in lens):large.extend([int(q.poldegree())]*int(e))
    return large,d

def main():
    p=int(sys.argv[1]);par=Pari();par.allocatemem(128<<20,512<<20,silent=True);par.default('nbthreads',1)
    for key in sys.argv[2:]:
        data=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text());x,y=map(par,data['projection'])
        for h,m in sorted(factors(key,p),key=lambda v:v[0].degrees()):
            if min(h.degrees())<4:continue
            F=par(str(h))*par.Mod(1,p); smooth=False
            fx,fy=F.deriv(x),F.deriv(y)
            for i in range(p):
                f=F.subst(x,i)
                if not f:continue
                if any(fy.subst(x,i).subst(y,j) or fx.subst(x,i).subst(y,j) for j in par.polrootsmod(f,p)):smooth=True;break
            ds,deg=cyclic(par,h,x,y,p);print(key,p,h.degrees(),'constant degree divides',field_degree(par,F,x,y,p),'smooth rational point',smooth,'cyclic degree',deg,'retained',ds,'sum',sum(ds),flush=True)

if __name__=='__main__':main()
