from fractions import Fraction as F
from math import gcd,isqrt
from itertools import combinations
from cypari2 import Pari
p=Pari()

def square(x):return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def edges(limit):
    graph={}
    for m in range(1,isqrt(2*limit)+2):
        for n in range(1,m):
            if (m+n)%2==0 or gcd(m,n)>1:continue
            x,y=sorted([abs(m*m-n*n-2*m*n),m*m-n*n+2*m*n]);
            for d in range(1,limit//y+1,2):graph.setdefault(d*x,set()).add(d*y)
    return graph

def make_curve(c):return p.ellinit([0,sum(c),0,sum(x*y for x,y in combinations(c,2)),c[0]*c[1]*c[2]])
def torsion_x(E):
 t=p.elltors(E);return {F(str(Q[0])) for i in range(int(t[1][0])) for j in range(int(t[1][1])) if len(Q:=p.elladd(E,p.ellmul(E,t[2][0],i),p.ellmul(E,t[2][1],j)))>1}

def check_fiber(a,u):
    cs=[-2*a,2*a,1+a*a,u*u+(a/u)**2]
    for c in combinations(cs,3):
        E=make_curve(c); rank=p.ellrank(p.ellminimalmodel(E),0)
        if int(rank[1])==0:
            xs=[x for x in torsion_x(E) if all(square(x+i) for i in cs)]
            vs=set()
            for x in xs:
                for eps in (1,-1):
                    m,n=[F(isqrt(i.numerator),isqrt(i.denominator)) for i in (x+2*a,x-2*a)];v=abs((m+eps*n)/2)
                    if all(square(2*(v*v+d*d)) for d in (1,a,u,a/u)):vs.add(v)
            return c,sorted(xs),sorted(vs)
    return None

if __name__=='__main__':
 import sys
 g=edges(int(sys.argv[1]));tr=[];sets=0
 for m,nn in g.items():
    for n in nn:
      for z in g.get(n,set()) & nn:
        if gcd(m,n,z)==1:tr.append((m,n,z))
        for w in g.get(z,set()) & g[n] & nn:
          if gcd(m,n,z,w)==1:print('4-clique',m,n,z,w,flush=True);sets+=1
 print('triangles',len(tr),'4-cliques',sets,flush=True)
 for tup in sorted(tr,key=lambda t:t[2])[:int(sys.argv[2])]:
    m,n,z=tup
    for a,u in [(F(z,m),F(n,m)),(F(n,m),F(z,m)),(F(z,n),F(m,n))]:
        out=check_fiber(a,u)
        print(tup,'a,u',a,u,'rank0 quotient',out,flush=True)
