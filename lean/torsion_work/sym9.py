from sympy import *
w,t=symbols('w t')
a=(2-w**2)/(2*w); s=(2+w**2)/(2*w)
b=(a-1/a+s)/2; c=(a-1/a-s)/2
K=a**2*b*c; A=a*b+a*c+b*c; h=a*b*c
m0=a-1/(2*a); s0=-1/(4*a); beta=1-K; L=t**2-beta
m=m0+(2*beta*m0-2*s0-2*K*t)/L
g=K+t*(m-m0)
print('identity1:',simplify(g**2-(K**2-K*(m**2-A-1)+(s0-m)**2-h**2)))
S=2-(m**2-A-1)/K; P=g/K
Fp=-(4*a**2+4*a*t+1)*(-4*a**4-4*a**3*t-5*a**2+4*t**2-2)/(4*a**2)
Fm=(2*a*t-1)*(2*a**2+2*a*t+1)*(2*a*t+2*t**2-1)/(2*a**2)
for name,X in [('S+2P',S+2*P),('S-2P',S-2*P)]:
    for fn,F in [('Fplus',Fp),('Fminus',Fm)]:
        r=factor(simplify(X/F))
        print(name,'/',fn,'=',r)
