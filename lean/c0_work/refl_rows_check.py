from sympy import *
t,K,a,b,c,d=symbols('tau K xa xb xc xd')
q=lambda x,y: 1+x*y
hb=b*q(t,a)-(t-a); hd=d*q(t,c)-(t-c); hK=1+t**2-K**2
print(expand(q(t,a)*q(t,b)-K*K-(t*hb+hK)))
G=q(a,c)*q(b,d)*q(t,a)*q(t,c)-(K*q(a,c))**2
print(expand(G-(q(a,c)*d*q(t,c)*hb+q(a,c)*(t-a)*hd+q(a,c)**2*hK)))
W=1+t*(a+c)-a*c
G=q(a,d)*q(b,c)*q(t,a)*q(t,c)-W**2
print(expand(G-((W*a+a*c*hb)*hd+W*c*hb)))
