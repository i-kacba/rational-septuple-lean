# DFS over label sets with pruning on number of distinct condition classes.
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
seen=set(); out=[]
for alpha in alphas:
    cand=[v for v in vecs if v!=alpha]
    lim=2*n+maxex
    def dfs(start,labs,C,zero):
        if len(labs)==K:
            r=Matrix([list(alpha)]+[list(l) for l in labs]).rank()
            N=len(C); ex=N-2*r
            if ex<=maxex and not (zero and any(even(v) for v in C)):
                key=(zero,tuple(sorted(C)))
                if key not in seen:
                    seen.add(key); out.append((ex,N,r,zero,alpha,labs,tuple(sorted(C))))
            return
        for i in range(start,len(cand)):
            l=cand[i]
            C2=set(C); z2=zero
            new=[canon(l)]+[canon(tuple(p+q-s for p,q,s in zip(l,m,alpha))) for m in labs]
            for v in new:
                if v==Z: z2=True
                else: C2.add(v)
            if len(C2)>lim: continue
            if z2 and any(even(v) for v in C2): continue
            dfs(i+1,labs+[l],C2,z2)
    C0=set(); z0=False
    if alpha==Z: z0=True
    else: C0.add(canon(alpha))
    dfs(0,[],C0,z0)
out.sort(key=lambda t:(t[0],t[1]))
for o in out: print(*o)
print('total',len(out))
