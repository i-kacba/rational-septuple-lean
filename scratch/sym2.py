from sympy import *
a,b,c,d=symbols('a b c d')
P=a*b*c*d; S=a+b+c+d; T=a*b*c+a*b*d+a*c*d+b*c*d
R=(a*b+1)*(a*c+1)*(a*d+1)*(b*c+1)*(b*d+1)*(c*d+1)
A=S*(P+1)+2*T
num=expand(A**2-4*R+(P-1)**4)
print(factor(num))
