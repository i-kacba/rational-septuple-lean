from sympy import *
t,x,y,u,m=symbols('tau x y u m')
io=lambda z:(t-z)/(1+t*z)
checks={
 'tau*io(x)+1': (t*io(x)+1, (1+t**2)/(1+t*x)),
 'x*io(x)+1': (x*io(x)+1, (1+2*t*x-x**2)/(1+t*x)),
 'io(x)io(y)+1': (io(x)*io(y)+1, (1+t**2)*(1+x*y)/((1+t*x)*(1+t*y))),
 'x*io(y)+1': (x*io(y)+1, (1+t*(x+y)-x*y)/(1+t*y)),
 'io(io(x))': (io(io(x)), x),
}
for k,(a,b) in checks.items(): print(k, simplify(a-b)==0)
# sigma/cos parametrization: sigma=sin2phi, kappa=cos2phi, x=(sigma+c)/kappa, tau=sigma/kappa
s,k,c1,c2=symbols('sigma kappa c1 c2')
tt=s/k; X1=(s+c1)/k; X2=(s+c2)/k
sub={k**2:1-s**2}
e1=simplify(((1+X1*X2)*k**2).subs(k**2,1-s**2)); print('1+x1x2 ->',factor(expand(e1)))
e2=simplify(((1+tt*(X1+X2)-X1*X2)*k**2).subs(k**2,1-s**2)); print('1+tau(x1+x2)-x1x2 ->',factor(expand(e2)))
e3=simplify(((1+2*tt*X1-X1**2)*k**2).subs(k**2,1-s**2)); print('1+2tau x-x^2 ->',factor(expand(e3)))
e4=simplify(((1+tt*X1)*k**2).subs(k**2,1-s**2)); print('1+tau x ->',factor(expand(e4)))
