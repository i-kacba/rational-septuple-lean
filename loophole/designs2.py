import itertools, sys
from math import gcd
from functools import reduce
from sympy import Matrix
def canon(v):
    for c in v:
        if c>0: return v
        if c<0: return tuple(-x for x in v)
    return v
def conds(alpha,labs):
    C=set([canon(alpha)])
    for l in labs: C.add(canon(l))
    for l1,l2 in itertools.combinations(labs,2):
        C.add(canon(tuple(p+q-r for p,q,r in zip(l1,l2,alpha))))
    z=tuple(0 for _ in alpha)
    zero = z in C
    C.discard(z)
    return C,zero
def even(v): return all(c%2==0 for c in v)
def run(n,R,k,maxex):
    vecs=[v for v in itertools.product(range(-R,R+1),repeat=n)]
    alphas=[tuple([0]*n)]+[tuple([m]+[0]*(n-1)) for m in range(1,R+1)]
    seen=set()
    for alpha in alphas:
        cand=[v for v in vecs if v!=alpha]
        for labs in itertools.combinations(cand,k):
            C,zero=conds(alpha,labs)
            N=len(C)
            if N>2*n+maxex: continue
            if zero and any(even(v) for v in C): continue
            r=Matrix([list(alpha)]+[list(l) for l in labs]).rank()
            ex=N-2*r
            if ex>maxex: continue
            key=(zero,tuple(sorted(C)))
            if key in seen: continue
            seen.add(key)
            print(ex,N,r,'k=2' if zero else 'kfree',alpha,labs,sorted(C),flush=True)
if __name__=='__main__':
    n,R,k,maxex=map(int,sys.argv[1:5])
    run(n,R,k,maxex)
