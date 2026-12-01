from cypari2 import Pari
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
p=Pari();x=p('x');q=F(5,16);z=q*q;D=1+z;a=z+1/z
mag=F(945574,150625);w=F(493,350)
E=p.ellinit([0,a,0,1,0])
def rt(v):
 r=F(isqrt(v.numerator),isqrt(v.denominator));assert r*r==v;return r
def pt(v):return [v*v,v*rt((v*v+z)*(v*v+1/z))]
P,Q=pt(mag),pt(w);L=p.ellsub(E,Q,P);u=F(str(L[0]));v=F(str(L[1]));print('L',u,v,'rank',p.ellrank(E)[:2]);print('order',p.ellorder(E,L));
M=(u*x-1)**2;J=2*(u*x*x+u*u*x+2*a*u*x+x+u);K=(x-u)**2
N1=M+z*x*J+z*z*x*x*K;N2=M+z**3*J+z**6*K;N3=x*x*M+z*x*J+z*z*K;polys=(N1,N2,N3)
for j,N in enumerate(polys):
 assert p.polisirreducible(N) or p.poldegree(p.gcd(N,p.deriv(N)))==0
 assert p.poldegree(p.gcd(N,x*(x+z)*(x+1/z)*(x-u)))==0
 print('degree',j+1,p.poldegree(N),'separable',p.poldegree(p.gcd(N,p.deriv(N)))==0)
for A,B in combinations(polys,2):assert p.poldegree(p.gcd(A,B))==0
print('all pairwise coprime')
