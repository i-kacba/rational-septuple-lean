from sympy import *
a1,a2,a3,a4,x=symbols('a1 a2 a3 a4 x')
P=a1*a2*a3*a4; L=(P-1)**2
N=(a1+a2+a3+a4)*(P+1)+2*(a1*a2*a3+a1*a2*a4+a1*a3*a4+a2*a3*a4)
V=[a1,a2,a3,a4,x]
from itertools import combinations
sig=lambda k: sum(prod(c) for c in combinations(V,k))
R5=(sig(1)-sig(5))**2-4*(1+sig(2)+sig(4))
Q=prod(1+u*w for u,w in combinations([a1,a2,a3,a4],2))
print(expand((L*x-N)**2-4*Q-L*R5))
a,b,c,d,e,f=symbols('a b c d e f')
R4=(a+b+c+d)**2-4*(1+a*b+a*c+a*d+b*c+b*d+c*d+a*b*c*d)
print(expand(R4-((a+d-b-c)**2-4*(1+a*d)*(1+b*c))))
