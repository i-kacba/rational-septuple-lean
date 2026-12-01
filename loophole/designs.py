# Enumerate monomial designs for {a,-1/a, x(mu_1..mu_k)}: labels mu_i = monomials (exponent vectors),
# a = monomial alpha. Conditions: alpha, lambda_i, lambda_i+lambda_j-alpha must lie in M (monomial in G_k).
# Count distinct +-classes of nonzero condition vectors N, rank r; excess = N - 2r.
import itertools, sys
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
def run(n,R,k,best_keep=40):
    vecs=[v for v in itertools.product(range(-R,R+1),repeat=n)]
    alphas=[tuple([0]*n)]+[tuple([m]+[0]*(n-1)) for m in range(1,R+1)]
    res=[]
    for alpha in alphas:
        cand=[v for v in vecs if v!=alpha]
        for labs in itertools.combinations(cand,k):
            C,zero=conds(alpha,labs)
            N=len(C)
            if N>2*n+3: continue
            r=Matrix([list(alpha)]+[list(l) for l in labs]).rank()
            ex=N-2*r
            res.append((ex,N,r,zero,alpha,labs,sorted(C)))
    res.sort(key=lambda t:(t[0],t[1]))
    return res[:best_keep]
if __name__=='__main__':
    n,R,k=map(int,sys.argv[1:4])
    for row in run(n,R,k):
        print(row)
