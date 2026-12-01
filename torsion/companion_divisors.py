from known import *
from math import isqrt
s=p('t');x=p('x');b0=b;c0=c
# x^2-s*x+j=0, j=(b-s)/c, so roots of this polynomial are x,M(x).
j=(b0-s)/c0;U=p(1);V=p(0)
for r in xs:U,V=U-r*V*j,V+r*(U+s*V)
N=U*U+U*V*s+V*V*j;Tr=2*U+s*V
Lin=1+b0*s+b0*b0*j; sq=N/Lin;p('corediv_tmp=0');assert p(f'issquare({sq},&corediv_tmp)');sqrtN=p('corediv_tmp');a0=p.polcoef(Lin,1);b1=p.polcoef(Lin,0);ss=(x*x-b1)/a0;G=p.subst(Tr,s,ss)+2*x*p.subst(sqrtN,s,ss)
fac=p.factor(G);print('degrees',[(int(p.poldegree(a)),int(k)) for a,k in zip(fac[0],fac[1])]);print('coeff len',len(str(G)));one=p(1);lead=p.pollead(G)
for g,k in zip(fac[0],fac[1]):
 if int(k)%2:one*=g/p.pollead(g)
Ff=one*lead;Ff*=p.denominator(Ff,1)**2
print('deg',p.poldegree(Ff),'ordinary control at', 'pair a,q or d,e on vertex parameters')
if __name__=='__main__':print('hyperell points',p.hyperellratpoints(Ff,100000),flush=True)
