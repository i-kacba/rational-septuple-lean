from sympy import symbols, expand
from itertools import combinations
from math import prod
a,b,c,d,T=symbols('a b c d T')
def s(V,k): return sum(prod(t) for t in combinations(V,k))
def R5(V): return (s(V,1)-s(V,5))**2-4*(1+s(V,2)+s(V,4))
M=a*b*c*d; L=(M-1)**2; N=s([a,b,c,d],1)*(M+1)+2*s([a,b,c,d],3)
R4=(a+b-c-d)**2-4*(1+a*b)*(1+c*d)
print('R5 quadratic in fifth:', expand(R5([a,b,c,d,T])-(L*T**2-2*N*T+R4))==0)
