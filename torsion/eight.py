from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,isqrt
from cypari2 import Pari
p=Pari()

def square(x): return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def search(k):
    E=p.ellinit([0,1+k**4,0,k**4,0]); r=p.ellrank(E); gens=r[3]
    if len(gens)==0:return 0,[]
    tors=p.elltors(E);R=p.ellmul(E,tors[2][0],2);points={}
    for kaa in product(range(-4,5),repeat=len(gens)):
        if not any(kaa): Q=[0]
        elif next(n for n in kaa if n)!=abs(next(n for n in kaa if n)):continue
        else:
            Q=[0]
            for n,P in zip(kaa,gens):Q=p.elladd(E,Q,p.ellmul(E,P,2*n))
        for j in range(4):
            q=p.elladd(E,Q,p.ellmul(E,R,j));
            if len(q)>1 and q[1]!=0:points[F(str(q[0]))]=(kaa,j)
    xs=sorted(points); vals=[]
    for x,y in combinations(xs,2):
        if square(y-x):vals.append((x,y,points[x],points[y]));
    return len(xs),vals

if __name__=='__main__':
 import sys
 lim=int(sys.argv[1]);seen=set()
 for n in range(2,lim+1):
  for m in range(1,n):
   if gcd(m,n)!=1 or (n+m)%2==0:continue
   k=F(2*m*n,n*n-m*m);k=min(1/k,k)
   if k in seen:continue
   seen.add(k)
   try:
    number,vals=search(k)
    if number:print(k,number,vals,flush=True)
   except Exception as e:print(k,type(e).__name__,e,flush=True)
