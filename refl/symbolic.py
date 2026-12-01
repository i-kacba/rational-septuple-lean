"""Exact algebra checks supporting REPORT.md. No floating-point operations."""
import sympy as S
from cypari2 import Pari
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
x,z,s,t,p,q,h,r,u,v,f=S.symbols('x z s t p q h r u v f', nonzero=True)
def zero(e): assert S.factor(e)==0,S.factor(e)
F=(x-1)*(x*x-s*s); X2=S.factor(S.diff(F,x)**2/(4*F)+1-2*x)
def translate(X,a):return a+S.diff(F,x).subs(x,a)/(X-a)
def B(X,Z):return s*s-X*Z
zero(B(x,translate(x,s))*B(x,translate(x,-s))-s*s*(1-x)*(x*x-2*x+s*s)**2/F)
N=S.cancel(B(x,translate(X2,s))).as_numer_denom()[0]; N=S.Poly(N,x).monic().as_expr()
zero(S.discriminant(N,x)-1638400*s**6*(s-1)**8*(s+1)**4*(5*s*s-32))
C=t*t*p*(2-p); A=p+t*t*(1-p); L=t*t*p*p;
psi=3+4*A+6*C+12*L+4*A*L-C*C
zero(psi.subs(t*t,h*h-1)+(h*h*p*p-(1+p)**2)**2-4*h*h*(1+p)**2)
P,Qq=u-1,v-1; S1=t*(2-P-Qq); S2=P+Qq+t*t*(1-P)*(1-Qq); S3=t*(P*(1-Qq)+Qq*(1-P)); M=P*Qq; DD=(1-M)**2; NUM=S1*(1+M)+2*S3; G=M*M-6*M-3+S1*S1-4*S2
zero((DD*t*t-2*NUM*t+G-DD)-u*v*(t*t*(u*v-4)-4))
zero((2*NUM-t*(2*DD-G))/t-((1+t*t)*(u-v)**2-u*u*v*v))
zero((G/DD).subs({t*t:h*h-1,v:h*u/(h+u)}, simultaneous=True)-2*h*u/(h*u-2*h-u))
g2=1+f*f;do=g2/2;pp=do-1;tt=2*f/(1-f*f)
zero(1+tt*tt*pp*pp-4*do+g2)
z2=r*r;K=S.symbols('K'); a2=1-K*K/(2*(1+K));sub_psi=3-4*a2-6*(1-K*K)+12*a2*(1-K*K)-4*a2*a2*(1-K*K)-(1-K*K)**2;zero(sub_psi)
gp=Pari();gp('default(nbthreads,1)');
for E in ([0,2,0,-3,0],[0,0,0,4,0],[0,0,0,-16,0]):
 ec=gp.ellinit(E);print('rank and torsion',E,list(map(int,gp.ellrank(ec)[:2])),gp.elltors(ec)[:2])
def verify(ss):
 vals=list(map(Q,ss.split()));assert all(vals) and len(set(vals))==len(vals);bad=[]
 for (i,a),(j,b) in combinations(enumerate(vals),2):
    w=1+a*b
    if w<0 or isqrt(w.numerator)**2!=w.numerator or isqrt(w.denominator)**2!=w.denominator:bad.append((i+1,j+1))
 return bad
assert verify('24/7 -1/7 7 -237336/4139527 161616/37249')==[]
assert verify('8700/8989 -8700/8989 10504/12905 -10504/12905')==[]
assert verify('119/120 -64/255 225/136 10924438/4197615 2368411749/1077855080 -811416375/1803721922 -922749440/2433039099')==[(4,6),(5,7)]
assert verify('8700/8989 -8700/8989 10504/12905 -10504/12905 18962874/24618245 -18962874/24618245')==[(5,6)]
assert verify('237336/1619527 64848/9025 66959159/80777263 81259087/66373609 46466880406485400107808968/2832531638629485892801')==[]
assert verify('24/7 649/7 551/343')==[]
print('All symbolic identities and exact tuple controls passed.')
