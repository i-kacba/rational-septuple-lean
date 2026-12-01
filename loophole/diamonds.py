# Diamonds {x1,x2 | z,w}: x1~x2, x1~z,x1~w,x2~z,x2~w (z,w not nec. adjacent). Test matching (x1x2)^2+(zw)^2 in 2*sq.
import sys
from math import gcd, isqrt
N=int(sys.argv[1])
def sq(n): return n>=0 and isqrt(n)**2==n
adj={}
def add(x,y):
    adj.setdefault(x,set()).add(y); adj.setdefault(y,set()).add(x)
m=2
while m*m//2<=2*N+10:
    for n in range(1,m):
        if (m-n)%2==0 or gcd(m,n)!=1: continue
        A=m*m-n*n; B=2*m*n; x=A+B; y=abs(A-B); g=gcd(x,y); x//=g; y//=g
        if min(x,y)==0: continue
        k=1
        while k*max(x,y)<=N: add(k*x,k*y); k+=1
    m+=1
nd=0; nm=0; k4=0
for x1 in sorted(adj):
    for x2 in adj[x1]:
        if x2<=x1: continue
        C=sorted(adj[x1]&adj[x2])
        for i in range(len(C)):
            for j in range(i+1,len(C)):
                z,w=C[i],C[j]
                if gcd(gcd(x1,x2),gcd(z,w))!=1: continue
                nd+=1
                e = z in adj[w]
                if e: k4+=1
                if x1*x2==z*w: continue
                v=(x1*x2)**2+(z*w)**2
                if v%2==0 and sq(v//2):
                    nm+=1
                    print('MATCH',x1,x2,z,w,'zw_edge' if e else 'no_zw_edge',flush=True)
print('diamonds',nd,'K4',k4,'matching-ok',nm)
