from sympy import *
z,x,y,u,v,Y,V=symbols('z x y u v Y V')
A=z+1/z
cx=x**3+A*x**2+x; cu=u**3+A*u**2+u
d=x-u
hP=((y-v)/d)**2-A-x-u; hN=((y+v)/d)**2-A-x-u
J=2*(u*x**2+u**2*x+2*A*u*x+x+u); M=(u*x-1)**2
G=expand(together(d**2*hP*hN-M)*1)
G=together(G)
num,den=fraction(G)
num=expand(num)
# express in Y=y^2, V=v^2 (num is even in y,v jointly?)
num=num.subs(y**4,Y**2).subs(v**4,V**2).subs(y**2,Y).subs(v**2,V)
print('has y/v:',num.has(y),num.has(v))
# find c1,c2 polynomials: num = c1*(Y-cx)+c2*(V-cu) (times den)
# reduce: substitute Y=cx+E1, V=cu+E2
E1,E2=symbols('E1 E2')
n2=expand(num.subs({Y:cx+E1,V:cu+E2}))
p=Poly(n2,E1,E2)
print('const term zero:',simplify(p.coeff_monomial(1))==0)
print('terms:',p.monoms())
c1=0; c2=0
for (i,j),cf in zip(p.monoms(),p.coeffs()):
    if (i,j)==(0,0): continue
    if i>=1: c1+=cf*E1**(i-1)*E2**j
    else: c2+=cf*E1**i*E2**(j-1)
c1=factor(c1.subs({E1:Y-cx,E2:V-cu})/den); c2=factor(c2.subs({E1:Y-cx,E2:V-cu})/den)
print('c1=',c1); print('c2=',c2)
print('check:',simplify(G-(c1*(Y-cx)+c2*(V-cu)).subs({Y:y**2,V:v**2})))
