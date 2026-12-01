from sympy import *
a,r,m=symbols('a r m')
b=(r**2-1)/a
# third element c with ac+1, bc+1 squares (generic param)
u=(2*a*m-2*b)/(b-a*m**2); s=1+u; c=(s**2-1)/a
p=a*b*c
disc=(a+b+c+3*p)**2-(p**2+1)*(a**2+b**2+c**2-2*a*b-2*a*c-2*b*c-3)
print(factor(together(disc)))
