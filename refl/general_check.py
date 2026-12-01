from sympy import *
z,u,v=symbols('z u v',positive=True)
sig=(z**2-1)/(z**2+1); kap=2*z/(z**2+1); tau=sig/kap
c=lambda w:(w**2-1)/(w**2+1)
x=lambda w:(sig+c(w))/kap
io=lambda y:(tau-y)/(1+tau*y)
def show(name,expr,target):
    print(name, simplify(expr-target)==0)
show('1+tau x', 1+tau*x(u), 2*(1+z**2*u**2)*(1+z**2)/((1+u**2)*(2*z)**2) )
show('1+x io(x)', 1+x(u)*io(x(u)), None) if False else None
e=factor(simplify(1+x(u)*io(x(u)))); print('1+x*io(x) =',e)
show('1+x_u x_v', 1+x(u)*x(v), 4*(1+z**2*u**2*v**2)*(1+z**2)/((1+u**2)*(1+v**2)*(2*z)**2))
show('1+x_u io(x_v)', 1+x(u)*io(x(v)), None) if False else None
e2=factor(simplify((1+x(u)*io(x(v)))*(1+tau*x(v)))); print('(1+x_u io(x_v))(1+tau x_v) =',e2)
