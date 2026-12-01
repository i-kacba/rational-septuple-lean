from sympy import *
a,u,y,Y=symbols('a u y Y')
c=a-1/a; t=c**2; r=a+1/a
A=t-1; B=-2*t; C=t
cub=u**3+A*u**2+B*u+C
uP=((r-y)/(2-u))**2-A-u-2
uN=((-r-y)/(2-u))**2-A-u-2
fn=4*u**4+8*t*u**3+(5*t**2-4*t)*u**2-8*t**2*u+4*t**2
G=expand(t**2*(u-2)**2*(1+u*uP/t)*(1+u*uN/t)-fn)
G=G.subs(y**4,Y**2).subs(y**2,Y)
assert not G.has(y)
cE=factor(cancel(together(G)/(Y-cub)))
print('FourCycle c_E =',cE)
print('check',simplify(together(G).subs(Y,cub)))
