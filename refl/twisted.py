# Twisted 4-cliques {u0..u3}: W(ui,uj)=2(ui^2+uj^2)(1+ui^2)(1+uj^2) square; then z=1/u0 and
# B: (1+z^2 uk^2 ul^2)(1+z^2)(1+uk^2)(1+ul^2) square for pairs among the other three.
import sys, itertools
from gmpy2 import mpq, is_square, gcd
from fractions import Fraction as F
from math import isqrt
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
H=int(sys.argv[1])
pool=sorted({mpq(p,q) for p in range(1,H+1) for q in range(1,H+1) if gcd(p,q)==1})
N=len(pool); sq1=[1+u*u for u in pool]; usq=[u*u for u in pool]
adj=[set() for _ in range(N)]
for i in range(N):
    for j in range(i+1,N):
        if issq(2*(usq[i]+usq[j])*sq1[i]*sq1[j]): adj[i].add(j); adj[j].add(i)
E=sum(len(a) for a in adj)//2
print('pool',N,'edges',E,flush=True)
tri=sum(1 for i in range(N) for j in adj[i] if j>i for k in adj[i]&adj[j] if k>j)
print('triangles',tri,flush=True)
k4=0; best=0
def sept(z,us):
    s=(z*z-1)/(z*z+1); kap=2*z/(z*z+1); tau=s/kap
    xs=[(s+(u*u-1)/(u*u+1))/kap for u in us]
    io=lambda y:(tau-y)/(1+tau*y)
    S=[tau]+xs+[io(x) for x in xs]
    S=[F(int(t.numerator),int(t.denominator)) for t in S]
    sq=lambda q: q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
    return S, len(set(S))==7 and all(t!=0 for t in S), sum(sq(a*b+1) for a,b in itertools.combinations(S,2))
for i in range(N):
    for j in adj[i]:
        if j<=i: continue
        for k in adj[i]&adj[j]:
            if k<=j: continue
            for l in adj[i]&adj[j]&adj[k]:
                if l<=k: continue
                k4+=1
                Q=[pool[i],pool[j],pool[k],pool[l]]
                for a in range(4):
                    z=1/Q[a]; us=[Q[b] for b in range(4) if b!=a]
                    nb=sum(issq((1+z*z*uk*uk*ul*ul)*(1+z*z)*(1+uk*uk)*(1+ul*ul)) for uk,ul in itertools.combinations(us,2))
                    S,ok,cnt=sept(z,us)
                    if nb>=2 or cnt>=20:
                        print('K4',[str(q) for q in Q],'u0=',str(Q[a]),'B',nb,'pairs',cnt,'distinct',ok,[str(t) for t in S] if cnt>=20 else '',flush=True)
print('K4 total',k4)
