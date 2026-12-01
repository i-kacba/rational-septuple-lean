# Degenerate septuple search in T-formulation:
# need t1..t5 in A_D (D=1+T^2 class) with T*ti*tj in A_D; then {-1/T, T, c(ti)} is a 7-set.
import sys, itertools
from gmpy2 import mpq, is_square, gcd
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
def A_param(T,D,k):
    if D==k*k: return None
    return T+2*D*(k-T)/(D-k*k)
def run(T,K):
    D=1+T*T
    pool=set()
    for p in range(-K,K+1):
        for q in range(1,K+1):
            if gcd(p,q)!=1: continue
            t=A_param(T,D,mpq(p,q))
            if t is None or t==0: continue
            t=abs(t)
            if t*T==1: continue
            pool.add(t)
    pool=sorted(pool); N=len(pool)
    TT=T*T
    adj=[[] for _ in range(N)]; E=0
    for i in range(N):
        x=TT*pool[i]*pool[i]
        for j in range(i+1,N):
            # also try sign: ti, tj up to sign give same c, product sign irrelevant (squared)
            if issq(D*(1+x*pool[j]*pool[j])):
                adj[i].append(j); E+=1
    adjs=[set(a) for a in adj]
    best=[]
    def expand(R,P):
        nonlocal best
        if len(R)>len(best): best=list(R)
        for v in sorted(P):
            if len(R)+1+len([w for w in P if w>v])<=len(best): continue
            expand(R+[v],{w for w in P if w>v and w in adjs[v]})
    for v in range(N): expand([v],set(adjs[v]))
    return N,E,[pool[i] for i in best]
if __name__=='__main__':
    lo,hi,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    for p in range(lo,hi):
        for q in range(1,p+1):
            if gcd(p,q)!=1: continue
            T=mpq(p,q)
            N,E,best=run(T,K)
            print(f"T={T} N={N} E={E} clique={len(best)} {[str(x) for x in best]}",flush=True)
