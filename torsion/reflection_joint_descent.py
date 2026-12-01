"""Least support products surviving the two mark descents on index n=3a+/-1."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from sys import argv
from reflection_prime_descent import p,primes,possible,eligible

def chi(t,q):return int(p.kronecker(t,q))

def signs(q):
    values=set()
    for m in range(q):
        if (1+m*m)%q:
            s=(4*m*(1-m*m)*pow(1+m*m,-2,q))%q;values.add((chi(4-3*s*s,q),chi(4+s*s,q)))
        else:values.add((chi(-3,q),1))
    return {(a,b) for a in [-1,1] for b in [-1,1] if any(x in (0,a) and y in (0,b) for x,y in values)}

def candidates(hi,kind):
    return [d for d in range(25,hi+1,24) if p.issquarefree(d) and all(possible(q,kind) for q in primes(d))]

@lru_cache(maxsize=None)
def both(d):
    for roots,scale,reciprocal in [((0,-4,12),-3,False),((3,4,-12),3,False),((16,12,-4),16,True)]:
        roots=[v*d for v in roots];E=p.ellinit([0,-sum(roots),0,sum(roots[i]*roots[j] for i,j in [(0,1),(1,2),(0,2)]),-roots[0]*roots[1]*roots[2]]);rank=p.ellrank(E,0)
        if int(rank[1])>0:continue
        T=p.elltors(E);ok=False
        for i in range(int(T[1][0])):
            for j in range(int(T[1][1])):
                P=p.elladd(E,p.ellmul(E,T[2][0],i),p.ellmul(E,T[2][1],j))
                if len(P)==1 or reciprocal and not P[0]:continue
                z=scale*d/P[0] if reciprocal else P[0]/(scale*d)
                if z>0 and z<1 and p.issquare(z) and p.issquare(1-z):ok=True
        if not ok:return False
    return True

def main(limit,elliptic):
    # Independent minima are found exhaustively up to a small cutoff first.
    minA=candidates(1000,'A')[0]; minB=candidates(1000,'B')[0];print('minimum individual twists',minA,minB)
    a=candidates(limit//minB,'A'); b=candidates(limit//minA,'B');local={int(q):signs(int(q)) for q in p.primes([5,100])}; tests=sorted((u*v,u,v) for u in a for v in b if u*v<=limit and gcd(u,v)==1);passed=0;filtered=0
    for t,u,v in tests:
        if any(chi(v,q)!=1 for q in primes(u)) or any(chi(u,q)!=1 for q in primes(v)):continue
        if any((chi(u,q),chi(v,q)) not in pat for q,pat in local.items() if t%q):continue
        passed+=1;print('passes local',t,u,v,flush=True)
        if not elliptic or eligible(u,'A') and eligible(v,'B') and both(t):
            print('first surviving',t,u,v,'least possible n',6*t-1,flush=True);break
        filtered+=1
    else:print('exhausted',limit,'least possible n exceeds',6*limit-1)
    print('candidate pairs up to limit',len(tests),'through first survivor local/rank failures',passed,filtered)
if __name__=='__main__':main(int(argv[1]),len(argv)>2)
