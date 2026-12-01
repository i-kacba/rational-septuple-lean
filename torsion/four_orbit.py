from sympy import symbols, resultant, discriminant, factor, Poly
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from cypari2 import Pari
u,t,z=symbols('u t z');N=4*u**4+8*t*u**3+(5*t*t-4*t)*u*u-8*t*t*u+4*t*t;Ns=factor((u-1)**4*N.subs(u,u/(u-1)))
assert factor(discriminant(N,u)-256*t**6*(t+4)**3*(25*t+36))==0
assert factor(resultant(N,Ns,u)-512*t**10*(t+2)*(t+4)**5)==0
p=Pari();x=p('x');y=p('y');a=F(8,15);b=-1/a;c=a+b;h=-c;K=h*h
E=p.ellinit([0,K-1,0,-2*K,K]);print('E rank and torsion',p.ellrank(E)[:2],p.elltors(E)[:2]);G=p.ellrank(E)[3][0];R=[2,a+1/a];S=[1,0];assert p.ellmul(E,R,2)==S
Q=p.elladd(E,[0,h],p.ellmul(E,G,2));d=F(str(Q[0]))/h;e=F(str(p.elladd(E,Q,S)[0]))/h
Q5=[a,b,c,d,e];assert len(set(Q5))==5 and 0 not in Q5
for xx,yy in combinations(Q5,2):
 v=xx*yy+1;assert v>=0 and isqrt(v.numerator)**2==v.numerator and isqrt(v.denominator)**2==v.denominator
print('exact 5',*Q5);P=4*x**4+8*K*x**3+(5*K*K-4*K)*x*x-8*K*K*x+4*K*K;EQ=p.ellinit(p.ellfromeqn(y*y-P));print('necessary quartic rank and torsion',p.ellrank(EQ)[:2],p.elltors(EQ)[:2]);
rootN=p.hyperellratpoints(P,10000);us={F(str(pt[0])) for pt in rootN};hits=[]
for U in us:
 v=U**3+(K-1)*U*U-2*K*U+K
 if v<0 or isqrt(v.numerator)**2!=v.numerator or isqrt(v.denominator)**2!=v.denominator:continue
 Q=[U,F(isqrt(v.numerator),isqrt(v.denominator))]; trio=[p.ellsub(E,Q,R),p(Q),p.elladd(E,Q,R)]
 if any(len(pt)<2 for pt in trio):continue
 V=[a,b,c,*(F(str(pt[0]))/h for pt in trio)];
 if len(set(V))==6 and 0 not in V and all((u:=j*l+1)>=0 and isqrt(u.numerator)**2==u.numerator and isqrt(u.denominator)**2==u.denominator for j,l in combinations(V,2)):hits.append(V)
print('quartic abscissae, sextuples, height 10^4',len(us),hits)
