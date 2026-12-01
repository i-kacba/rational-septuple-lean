from sympy import *
a,m,n=symbols('a m n')
def c_of(m):
    s=(a*m*m-2*m-a)/(1+m*m)
    return (s*s-1)/a
c=factor(c_of(m)); print('c(m)=',c)
e=factor(together(c_of(m)*c_of(n)+1)); print('cd+1=',e)
