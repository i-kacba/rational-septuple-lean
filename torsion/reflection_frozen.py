"""Elliptic projections for fixed pair labels from the generic 3P quintuple."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt
from cypari2 import Pari
import sys
p=Pari(); x=p('x'); y=p('y');p.allocatemem(120000000,silent=True)
def sq(u):return u>=0 and isqrt(u.numerator)**2==u.numerator and isqrt(u.denominator)**2==u.denominator
def run(m):
    a=abs(4*m*(1-m*m)/(1+m*m)**2);b=8*a*(4-a*a)/(4+a*a)**2
    L=[(1,1),(1,-1),(1,-a),(1,-b),(1+a*b,-a-b)]
    assert all(sq(F(u+v*w)) for u,v in L for w in [a,b]);rec=[];positive=0;unknown=0
    for n in (3,4):
        for group in combinations(range(5),n):
            h=p(1); selected=[L[i] for i in group];r=-F(selected[0][0],selected[0][1]) if n==4 else None
            for u,v in selected:
                h*=u+v*x if n==3 else ((u+v*r)*x+v)
            c=p.pollead(h); E=p.ellinit([0,p.polcoef(h,2),0,p.polcoef(h,1)*c,p.polcoef(h,0)*c*c]);rank=p.ellrank(p.ellminimalmodel(E),0)
            if int(rank[0])>0:positive+=1;continue
            if int(rank[1])>0:unknown+=1;continue
            T=p.elltors(E);assert len(T[1])==2; us=set()
            for i in range(int(T[1][0])):
                for j in range(int(T[1][1])):
                    H=p.elladd(E,p.ellmul(E,T[2][0],i),p.ellmul(E,T[2][1],j));
                    if len(H)==1:
                        if r is not None:us.add(r)
                        continue
                    z=F(str(H[0]/c));
                    if n==3:us.add(z)
                    elif z:us.add(r+1/z)
            eligible=sorted(w for w in us if all(sq(F(u+v*w)) for u,v in L));rec.append((group,eligible))
    print('m',m,'a,b',a,b,'positive/unknown',positive,unknown,'rank0',rec,flush=True)
if __name__=='__main__':
    stop=int(sys.argv[1]);done=set()
    for h in range(2,stop+1):
        for j in range(1,h):
            if gcd(j,h)>1:continue
            m=F(j,h);a=abs(4*m*(1-m*m)/(1+m*m)**2);
            if a not in done:run(m);done.add(a)
