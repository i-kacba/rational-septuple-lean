# RotatedFive: square classes of all radicands of {0,h,a,b,v,z} in Q(f) (g^2 = 1+f^2).
from sympy import *
f=symbols('f')
s=2*f/(1+f**2); k=(1-f**2)/(1+f**2)
h=s/k
a=(s-1)*(s**2-4*s-4)/(k*(s-2)**2)
b=(s+1)*(s**2+4*s-4)/(k*(s+2)**2)
r=4*s/(4-s**2)
v=(s*(1+r**2)-2*r)/k
m=h*a*b*v
z=2*((h+a+b+v)*(1+m)+2*(h*a*(b+v)+b*v*(h+a)))/(1-m)**2
def cls(e):
    e=factor(cancel(e))
    n,d=fraction(e)
    c,fl=factor_list(n*d)
    odd=[p for p,ex in fl if ex%2]
    return c, odd
names={'h':h,'a':a,'b':b,'v':v,'z':z}
print('1+ab-r^2 =',simplify(1+a*b-r**2))
print('1+v^2 class', cls(1+v**2))
print('h(1-ab)-(a+b) =', simplify(h*(1-a*b)-(a+b)))
ks=list(names)
for i in range(len(ks)):
    for j in range(i+1,len(ks)):
        print(ks[i],ks[j],cls(1+names[ks[i]]*names[ks[j]]))
