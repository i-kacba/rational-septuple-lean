# Loophole search: 7-set {a,-1/a,c1..c5}, ci in C_a, ci*cj+1 square.
# Parametrize by t (a = tan(psi/2+pi/4)) and circle points.
import sys, itertools
from fractions import Fraction as F
import gmpy2
from gmpy2 import mpq, is_square
def issq(q):
    return q>=0 and is_square(q.numerator) and is_square(q.denominator)
def c_of(a,m):
    s=(a*m*m-2*m-a)/(1+m*m)
    return (s*s-1)/a
def run(a,B):
    a=mpq(a)
    pool=set()
    for p in range(-B,B+1):
        for q in range(1,B+1):
            if gmpy2.gcd(p,q)!=1: continue
            c=c_of(a,mpq(p,q))
            if c!=0 and c!=a and c!=-1/a: pool.add(c)
    pool=sorted(pool)
    N=len(pool)
    adj=[set() for _ in range(N)]
    E=0
    for i in range(N):
        ci=pool[i]
        for j in range(i+1,N):
            if issq(ci*pool[j]+1):
                adj[i].add(j); adj[j].add(i); E+=1
    # clique search (Bron-Kerbosch style limited) for size>=4
    best=[]
    def expand(R,P):
        nonlocal best
        if len(R)>len(best): best=list(R)
        if len(R)+len(P)<=len(best) and len(best)>=5: return
        for v in sorted(P):
            expand(R+[v], P & adj[v] & set(range(v+1,N)) if False else {w for w in P if w>v and w in adj[v]})
    for v in range(N):
        expand([v],{w for w in adj[v] if w>v})
    return N,E,[pool[i] for i in best]
if __name__=='__main__':
    lo,hi,B=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    # a = p/q > 1, gcd 1, p in [lo,hi)
    for p in range(lo,hi):
        for q in range(1,p):
            if gmpy2.gcd(p,q)!=1: continue
            a=mpq(p,q)
            N,E,best=run(a,B)
            k=len(best)
            if k>=3:
                print(f"a={a} N={N} E={E} clique={k} {[str(x) for x in best]}",flush=True)
