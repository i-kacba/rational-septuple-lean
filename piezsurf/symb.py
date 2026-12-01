import sympy as sp, time
from itertools import combinations
from math import prod
a,U,V,r,R=sp.symbols('a U V r R')
s=r/(r-1)
p=r**2-1; q=(2*r-1)/(r-1)**2; M=sp.factor(p*q)
print('M=',M)
b=V/a; c=U/a; d=p/a
def esym(xs,k): return sum(prod(cc) for cc in combinations(xs,k))
quad=[a,b,c,d]
N=sp.together(esym(quad,1)*(M+1)+2*esym(quad,3))
e=(N-2*R)/(M-1)**2; f=(N+2*R)/(M-1)**2
R2=sp.factor((1+U)*(1+V)*r**2*s**2*(1+M/U)*(1+M/V))
print('R^2=',R2)
t=time.time()
q4=[a,b,c,e]
m4=prod(q4)
x=2*(esym(q4,1)*(m4+1)+2*esym(q4,3))/(m4-1)**2-d
def R5(*v): return (esym(v,1)-esym(v,5))**2-4*(1+esym(v,2)+esym(v,4))
G=R5(b,d,e,f,x)
G=sp.together(G)
num,den=sp.fraction(G)
num=sp.expand(num)
print('expanded',time.time()-t, 'terms', len(num.as_ordered_terms()))
# reduce a^2 -> U V / q, R^2 -> R2
P=sp.Poly(num,a,R)
print('deg a',P.degree(a),'deg R',P.degree(R))
