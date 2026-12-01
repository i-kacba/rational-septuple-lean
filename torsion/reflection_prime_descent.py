"""Uniform p-adic descent on the marked 3-division specializations."""
from functools import lru_cache
from math import gcd,isqrt
from itertools import combinations
from sys import argv
from cypari2 import Pari
p=Pari()

@lru_cache(maxsize=None)
def primes(a):return [int(q) for q in p.factor(a)[0]]

@lru_cache(maxsize=None)
def possible(q,kind):
    if q in (2,3) or q%4!=1:return False
    z=(4*pow(3,-1,q))%q if kind=='A' else -4%q
    if pow(z,(q-1)//2,q)!=1:return False
    s=int(p.lift(p.sqrt(p.Mod(z,q))));return all(pow(v%q,(q-1)//2,q) in (0,1) for v in (1+s,1-s))

def twists(a,kind):
    out=[1]
    for q in primes(a):
        if possible(q,kind):out += [v*q for v in out]
    return [v for v in out if v%24==1]

@lru_cache(maxsize=None)
def eligible(d,kind):
    if d==1:return False
    # delta multiplies each cubic root.
    base=(0,3,4) if kind=='A' else (0,-1,4)
    t=[d*b for b in base];E=p.ellinit([0,-sum(t),0,t[1]*t[2],0]);rank=p.ellrank(E,0)
    if int(rank[1])>0:return True
    T=p.elltors(E)
    for i in range(int(T[1][0])):
        for j in range(int(T[1][1])):
            P=p.elladd(E,p.ellmul(E,T[2][0],i),p.ellmul(E,T[2][1],j));
            if len(P)==1:continue
            z=P[0]/(3*d) if kind=='A' else -P[0]/d
            if z>0 and z<1 and p.issquare(z) and p.issquare(1-z):return True
    return False

def run(bound):
    clean=[0,0,0];after=[0,0,0];cases=[]; surviving=[]
    for a in range(2,bound+1,2):
        A=twists(a,'A');B=twists(a,'B'); hA=any(x>1 for x in A);hB=any(x>1 for x in B);clean[0]+=hA;clean[1]+=hB;clean[2]+=hA and hB
        if hA and hB:cases.append((a,A,B))
        aA=any(eligible(x,'A') for x in A); aB=any(eligible(x,'B') for x in B);after[0]+=aA;after[1]+=aB;after[2]+=aA and aB
        if aA and aB:surviving.append((a,A,B))
    print('even a through',bound,'possible before elliptic rank tests',clean,'after',after,'first locally surviving',cases[:5],'first surviving rank tests',surviving[:5]);
    print('d=1 ranks',[(kind,str(p.ellrank(p.ellinit([0,aa,0,bb,0]))[:2]),str(p.elltors(p.ellinit([0,aa,0,bb,0])))) for kind,aa,bb in [('A',-7,12),('B',-3,-4)]])
if __name__=='__main__':run(int(argv[1]))
