"""Verify the marked genus-three component and rational inverse of the labelled entry map."""
from cypari2 import Pari
from fractions import Fraction as Q
from itertools import combinations
from math import prod
p=Pari();p('default(nbthreads,1)');p.allocatemem(48_000_000,256_000_000,silent=True)
X=p('x');l=p('z');D=(5*l**4+10*l*l+1)*(5*l**4-22*l*l+33);T=(l*l-1)**3*(5*l**4+10*l*l+1);W=p.Mod(X,X**2-D)
a2=8*(l*l-1)**2*(3*l**3+l**2+5*l-1)*(5*l**5-11*l**4+2*l**3-22*l*l-7*l+1);a1=(l*l-1)*(25*l**12-30*l**10-1553*l**8-4356*l**6-3033*l**4+770*l*l-15)
a=(-a1+T*W)/(2*a2);r=(3*l*l+1)/(2*(l*l-1));b=(r*r-1)/a;S=a+b;C=l*(l*l+3)/(l*l-1);c=S+C;M=S+(2*r*r-1)*c;P=(r*r-1)*(l*l-1);K=(P**2-6*P-3)/4;d=(K-2*a*M)/(b-a);m=2*M-d
e=4*l*(l*S+l*l*(r-1)+(r+1))/(l*l*(r-1)-(r+1))**2;f=4*l*(4*r*r-1)*(l*(4*r*r-1)*S+l*l*(2*r-1)**2*(r+1)+(2*r+1)**2*(r-1))/(l*l*(2*r-1)**2*(r+1)-(2*r+1)**2*(r-1))**2
v=[-d,-e,-b,-a,-m,-f,-c];B2=[(0,1,2,5),(0,1,4,6),(0,2,3,6),(1,3,4,5),(2,3,4,6),(0,1,2,3,4),(0,2,3,4,5)]
def mark(x):return (sum(x)-(prod(x) if len(x)==5 else 0))**2-4*(1+sum(prod(t) for t in combinations(x,2))+sum(prod(t) for t in combinations(x,4)))
assert all(mark([v[i] for i in B])==0 for B in B2)
assert (v[0]*v[2]*v[3]*v[4]-1)**2==4*(1+v[0]*v[2])*(1+v[3]*v[4]);L=1+d*m;assert L==l*l and (c-a-b)*(L-1)/(L+3)==l and (2*a2*a+a1)/T==W
at=lambda g:Q(str(g.lift().subst(X,55).subst(l,-2)));point=tuple(map(at,v));print('physical',point,'failed radicand',1+point[5]*point[6]);print('all defining marks, forward map and inverse hold in Q(lambda,W); verified')
