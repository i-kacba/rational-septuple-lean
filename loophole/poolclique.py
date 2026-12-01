# Parent's (T,t) form: t in A_D (D=1+T^2), edge iff (1+T^2)(1+(T t_i t_j)^2) is a square.
# Pool: t = (T(n^2-1)-2n)/(n^2-1+2Tn), n=r/s small. Find max cliques (4 => degenerate sextuple, 5 => septuple).
import sys, time
from fractions import Fraction as Fr
from math import gcd
from multiprocessing import Pool
import gmpy2
def issq(q): return q>=0 and gmpy2.is_square(q.numerator) and gmpy2.is_square(q.denominator)
def pool_for(T,R):
    P=set()
    for s in range(1,R+1):
        for r in range(-R,R+1):
            if gcd(r,s)!=1: continue
            n=Fr(r,s); den=n*n-1+2*T*n
            if den==0: continue
            t=abs((T*(n*n-1)-2*n)/den)
            if t==0 or T*T*t*t==1: continue
            P.add(t)
    return sorted(P)
def work(args):
    T,R=args
    P=pool_for(T,R); D=1+T*T; N=len(P)
    adj=[set() for _ in range(N)]
    for i in range(N):
        ti=T*P[i]
        for j in range(i+1,N):
            u=ti*P[j]
            if issq(D*(1+u*u)): adj[i].add(j); adj[j].add(i)
    best=[]; cl4=[]
    def bk(Rs,Ps,Xs):
        nonlocal best
        if not Ps and not Xs:
            if len(Rs)>len(best): best=list(Rs)
            if len(Rs)>=4: cl4.append([str(P[k]) for k in Rs])
            return
        piv=max(Ps|Xs,key=lambda u:len(adj[u]&Ps))
        for v in list(Ps-adj[piv]):
            bk(Rs+[v],Ps&adj[v],Xs&adj[v]); Ps=Ps-{v}; Xs=Xs|{v}
    bk([],set(range(N)),set())
    E=sum(len(a) for a in adj)//2
    return (str(T),N,E,len(best),cl4[:5])
if __name__=='__main__':
    M,R,np_=map(int,sys.argv[1:4])
    Ts=set()
    for q in range(1,M+1):
        for p in range(1,M+1):
            if gcd(p,q)==1 and p!=q: Ts.add(min(Fr(p,q),Fr(q,p)))
    # also the D=1 (strong) and D=2 sectors explicitly: T=2mn/(m^2-n^2) and 1+T^2=2*square
    for m in range(2,40):
        for n in range(1,m):
            if gcd(m,n)==1:
                Ts.add(min(Fr(2*m*n,m*m-n*n),Fr(m*m-n*n,2*m*n)))
                g=abs(Fr(m*m-2*m*n-n*n,m*m+2*m*n-n*n))
                if g not in (0,1): Ts.add(min(g,1/g))
    Ts=sorted(Ts,key=lambda q:max(q.numerator,q.denominator))
    print('num T',len(Ts),flush=True)
    t0=time.time(); hist={}
    with Pool(np_) as pool:
        for T,N,E,k,c4 in pool.imap_unordered(work,[(T,R) for T in Ts]):
            hist[k]=hist.get(k,0)+1
            if k>=4: print('CLIQUE',k,'T=',T,'N',N,'E',E,c4,flush=True)
    print('max-clique histogram',sorted(hist.items()),'time',round(time.time()-t0),flush=True)
