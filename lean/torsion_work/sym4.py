from sympy import *
x,e1,e2,e3,r1,r2,r3=symbols('x e1 e2 e3 r1 r2 r3')
A=-(e1+e2+e3); B=e1*e2+e1*e3+e2*e3
cub=(x-e1)*(x-e2)*(x-e3)
print('doubling identity:',expand((3*x**2+2*A*x+B)**2-((x-e1)**2-(e1-e2)*(e1-e3))**2-4*(A+2*x+e1)*cub)==0)
x0=e1+r1**2
sub={e2:x0-r2**2,e3:x0-r3**2}
xq=x0+r1*r2+r1*r3+r2*r3; yq=(r1+r2)*(r1+r3)*(r2+r3); j=r1+r2+r3
print('halving slope:',expand((j*2*yq-(3*xq**2+2*A*xq+B)).subs(sub))==0)
print('halving x:',expand((j**2-A-xq-xq-x0).subs(sub))==0)
print('halving y:',expand((j*(xq-x0)-yq-r1*r2*r3).subs(sub))==0)
print('Q on curve:',expand((yq**2-((xq-e1)*(xq-e2)*(xq-e3))).subs(sub))==0)
