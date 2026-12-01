import sympy as s
from fractions import Fraction as F

X,r,u,z=s.symbols('X r u z')
p=r*r-1
Y=X+2*r*u
q=u*u-1
K=2*X-Y
L=4*r*r-1
Z=2*K+L*Y
h=K*K+K*L*Y+L*L*q
g=s.Poly((1+X*z+p*z*z)*(1+Y*z+q*z*z)*(1+Z*z+h*z*z),z)
e1,e2,e4,e5,e6=[g.nth(i) for i in (1,2,4,5,6)]
G=s.factor((e1-e5)**2-4*(1+e6)*(1+e2+e4+e6))
print('P6 factor',G,flush=True)
a=s.Rational(207,44); b=s.Rational(-589,3036); c=s.Rational(24480,12397); d=s.Rational(14773,3381)
r0=s.Rational(13,44); u0=(c+d-a-b)/(2*r0)
print('values',a+b,r0,u0,[v.subs({X:a+b,r:r0,u:u0}) for v,n in s.factor_list(G)[1]],flush=True)
