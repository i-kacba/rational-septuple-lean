from sympy import *
w,t,L=symbols('w t L')
a=(2-w**2)/(2*w)
K=-(w**2-1)*(w**2-4)/(4*w**2)
A=(w**4-2*w**3-6*w**2+4*w+4)*(w**4+2*w**3-6*w**2-4*w+4)/(4*w**2*(w**2-2)**2)
h=(w**2-1)*(w**2-4)/(2*w*(w**2-2))
m0=a-1/(2*a); s0=-1/(4*a); beta=1-K
m=m0+(2*beta*m0-2*s0-2*K*t)/L
g=K+t*(m-m0)
rel=L-(t**2-beta)       # hLdef.lhs - hLdef.rhs
def coef(G):
    G=together(G)
    num,den=fraction(G)
    q,r=div(Poly(expand(num),t), Poly(expand(-(rel*L)*0+ (t**2-beta-L)*(-1)),t))  # divide by (L - t^2 + beta) as poly in t
    assert simplify(r.as_expr())==0, 'remainder nonzero'
    return simplify(q.as_expr()/den)
G1=g**2-(K**2-K*(m**2-A-1)+(s0-m)**2-h**2)
S=2-(m**2-A-1)/K; P=g/K
Fp=-(4*a**2+4*a*t+1)*(-4*a**4-4*a**3*t-5*a**2+4*t**2-2)/(4*a**2)
Fm=(2*a*t-1)*(2*a**2+2*a*t+1)*(2*a*t+2*t**2-1)/(2*a**2)
for name,G in [('I1',G1),('kp',Fp-(S+2*P)*L**2),('km',Fm-(S-2*P)*L**2)]:
    c=coef(G)
    print(name,'check',simplify(G-c*rel)==0)
    print(name,'coef =',str(factor(c)).replace('**','^'))
