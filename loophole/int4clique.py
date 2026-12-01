# Integer search: x_i^2 + x_j^2 = 2*square for all pairs among 4 positive integers <= N.
# Primitive pairs: x+y=A, x-y=B with A^2+B^2 Pythagorean -> x=(A+B)/2, y=|A-B|/2.
import sys, itertools
from math import gcd, isqrt
N=int(sys.argv[1])
adj={}
def add(x,y):
    adj.setdefault(x,set()).add(y); adj.setdefault(y,set()).add(x)
# primitive Pythagorean triples (m^2-n^2, 2mn, m^2+n^2); legs A,B; x=(A+B)/2, y=|A-B|/2 need A+B even -> scale by 2 when odd
cnt=0
m=2
while True:
    if m*m//2>2*N+10: break
    for n in range(1,m):
        if (m-n)%2==0 or gcd(m,n)!=1: continue
        A=m*m-n*n; B=2*m*n
        # x,y = (A+B)/2,(|A-B|)/2 if integers; A odd,B even -> A+B odd -> use 2x scaling: x=A+B, y=|A-B|
        x=A+B; y=abs(A-B)
        g=gcd(x,y); x//=g; y//=g
        if x>N and y>N: continue
        if min(x,y)==0: continue
        k=1
        while k*max(x,y)<=N:
            add(k*x,k*y); cnt+=1; k+=1
    m+=1
print('edges',cnt,'vertices',len(adj),flush=True)
found=0; tri=0
for x in sorted(adj):
    nx=adj[x]
    for y in nx:
        if y<=x: continue
        common=nx & adj[y]
        common={z for z in common if z>y}
        tri+=len(common)
        if len(sys.argv)>2:
            for z in common:
                if gcd(gcd(x,y),z)==1: print("TRI",x,y,z)
        for z in common:
            c2=common & adj[z]
            for w in c2:
                if w>z and gcd(gcd(x,y),gcd(z,w))==1:
                    print('K4',x,y,z,w,flush=True); found+=1
print('triangles',tri,'K4 found',found)
