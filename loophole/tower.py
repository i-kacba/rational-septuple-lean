# Enumerate designs (K labels) and test for a linear elliptic tower in SOME unimodular coordinates.
import itertools, sys
from sympy import Matrix
def canon(v):
    for c in v:
        if c>0: return v
        if c<0: return tuple(-x for x in v)
    return v
def even(v): return all(c%2==0 for c in v)
n,R,K,maxex=map(int,sys.argv[1:5])
Z=tuple([0]*n)
vecs=[v for v in itertools.product(range(-R,R+1),repeat=n)]
alphas=[Z]+[tuple([m]+[0]*(n-1)) for m in range(1,R+1)]
# small unimodular matrices for coordinate changes
mats=[]
for ent in itertools.product(range(-1,2),repeat=n*n):
    M=Matrix(n,n,ent)
    if abs(M.det())==1: mats.append(M)
def tower_ok(C,zero):
    # C: list of condition vectors (rank n assumed). Try each coordinate change M: w = M v.
    best=None
    for M in mats:
        W=[tuple(M*Matrix(v)) for v in C]
        ok=True; levels=[0]*n; nonlin=0
        for w in W:
            nz=[i for i in range(n) if w[i]!=0]
            j=nz[-1]
            levels[j]+=1
            if j>0 and abs(w[j])!=1: ok=False;break
        if not ok: continue
        # level 0 = first variable alone
        cap0 = 2 if zero else 2  # free k: x1 class free + 1 more nonlinear; k=2: up to 2 linear (but only 1 linear class)
        if levels[0]>2: continue
        if any(l>2 for l in levels[1:]): continue
        return M,levels
    return None
seen=set()
for alpha in alphas:
    cand=[v for v in vecs if v!=alpha]
    for labs in itertools.combinations(cand,K):
        C=set([canon(alpha)]); 
        for l in labs: C.add(canon(l))
        for l1,l2 in itertools.combinations(labs,2): C.add(canon(tuple(p+q-r for p,q,r in zip(l1,l2,alpha))))
        zero=Z in C; C.discard(Z)
        if zero and any(even(v) for v in C): continue
        N=len(C)
        if N>2*n+maxex: continue
        r=Matrix([list(alpha)]+[list(l) for l in labs]).rank()
        if r<n: continue
        key=(zero,tuple(sorted(C)))
        if key in seen: continue
        seen.add(key)
        t=tower_ok(sorted(C),zero)
        if t: print('TOWER',N-2*r,N,r,'k=2' if zero else 'kfree',alpha,labs,sorted(C),list(t[0]),t[1],flush=True)
print('designs',len(seen))
