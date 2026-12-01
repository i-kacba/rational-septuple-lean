from sympy import *
T,t,s,r=symbols('T t s r',positive=True)
c=lambda x:(T**2*x**2-1)/(T*(1+x**2))
c0=T-1/T
e=(c0-c(t)-c(s))/(c(t)*c(s)+1)
sol=solve(Eq(c(r),e),r)
for so in sol: print(factor(simplify(so)))
