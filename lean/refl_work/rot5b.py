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
for nm,e in [('h',h),('a',a),('b',b),('v',v),('m',m),('z',z)]:
    e=factor(cancel(e)); n,d=fraction(e)
    print(nm, 'deg', degree(n,f), degree(d,f)); print('  ', e)
def root(e):
    e=factor(cancel(e)); n,d=fraction(e)
    c,fl=factor_list(n*d)
    g=1
    W=sqrt(c) if c>0 else None
    out=Integer(1)
    for p,ex in fl:
        out*=p**(ex//2)
    return factor(sqrt(c)*out/d)
names={'h':h,'a':a,'b':b,'v':v,'z':z}
print('W(1+v^2)=',root(1+v**2))
