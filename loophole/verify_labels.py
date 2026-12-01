# Verify the label-coordinate identities (paper 75 sec 6.1) and the W-param of C_a.
from sympy import symbols, simplify, factor, together
a,m,n=symbols('a mu nu')
x=lambda t:(a**2-t**2)/(a*(1+t**2))
print(factor(together(1+a*x(m))), '|', factor(together(1-x(m)/a)))
print(factor(together(1+x(m)*x(n) - (1+a**2)*(1+(m*n/a)**2)/((1+m**2)*(1+n**2)))))
print('x(mu)+x(1/mu)=',factor(together(x(m)+x(1/m))))
