# Augmented T-formulation clique search: pool closed under t->1/t and triangle completion r=1/(T t s).
import sys, itertools
from gmpy2 import mpq, is_square, gcd
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
def A_param(T,D,k):
    if D==k*k: return None
    return T+2*D*(k-T)/(D-k*k)
def run(T,K,rounds=2):
    D=1+T*T; TT=T*T
    inG=lambda x: issq(D*(1+x*x))
    pool=set()
    for p in range(-K,K+1):
        for q in range(1,K+1):
            if gcd(p,q)!=1: continue
            t=A_param(T,D,mpq(p,q))
            if t is None or t==0: continue
            t=abs(t)
            if t*T==1: continue
            pool.add(t)
            if T/t!=1: pool.add(1/t)
    pool=sorted(pool)
    idx={t:i for i,t in enumerate(pool)}
    adj={t:set() for t in pool}
    def add_edges(newnodes, allnodes):
        for x in newnodes:
            xx=TT*x*x
            for y in allnodes:
                if y!=x and y not in adj[x] and issq(D*(1+xx*y*y)):
                    adj[x].add(y); adj[y].add(x)
    add_edges(pool,pool)
    for _ in range(rounds):
        new=set()
        for x in list(adj):
            for y in adj[x]:
                if x<y:
                    r=abs(1/(T*x*y))
                    if r not in adj and r*T!=1: new.add(r)
        if not new: break
        for r in new: adj[r]=set()
        allnodes=list(adj)
        add_edges(new, allnodes)
    nodes=sorted(adj); 
    best=[]
    order={v:i for i,v in enumerate(nodes)}
    def expand(R,P):
        nonlocal best
        if len(R)>len(best): best=list(R)
        for v in sorted(P,key=order.get):
            rest={w for w in P if order[w]>order[v]}
            if len(R)+1+len(rest)<=len(best): continue
            expand(R+[v],{w for w in rest if w in adj[v]})
    for v in nodes: expand([v],set(adj[v]))
    E=sum(len(a) for a in adj.values())//2
    return len(nodes),E,best
if __name__=='__main__':
    lo,hi,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    for p in range(lo,hi):
        for q in range(1,p+1):
            if gcd(p,q)!=1: continue
            T=mpq(p,q)
            N,E,best=run(T,K)
            tag=" <<<<<" if len(best)>=4 else ""
            print(f"T={T} N={N} E={E} clique={len(best)} {[str(x) for x in best]}{tag}",flush=True)
