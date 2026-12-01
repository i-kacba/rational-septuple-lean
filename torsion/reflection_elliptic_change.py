"""Conjugate sections from X(W)=1+c*k on elliptic base curves."""
from cypari2 import Pari
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import sympy as sp

def symbolic():
    c,k=sp.symbols('c k');den=4*c*(2*c+(1+c*c)*k); a=(c*c-1)**2
    qa=den**2-2*a*k*k*den+a*a*k*k;qb=den**2+6*a*den+a*a*k*k
    print('disc A,B and resultant',*(sp.factor(z) for z in (sp.discriminant(qa,k),sp.discriminant(qb,k),sp.resultant(qa,qb,k))),sep='\n')
    for v in [1,-1]: print(v,sp.factor(qa.subs(k,v)),sp.factor(qb.subs(k,v)))

def examples():
    p=Pari();m,y=p('x'),p('y');k=(m**4-6*m*m+1)/(1+m*m)**2
    for c in (2,3,4,9):
        f=c*(2*c*(1+m*m)**2+(1+c*c)*(m**4-6*m*m+1));d=4*c*(2*c+(1+c*c)*m);a=(c*c-1)**2; qa=d*d-2*a*m*m*d+a*a*m*m
        eq=p.ellinit(p.ellfromeqn(y*y-f));ea=p.ellinit(p.ellfromeqn(y*y-qa));pts=p.hyperellratpoints(f,2500);ms={F(str(row[0])) for row in pts}; ordinary=sorted((abs(t) for t in ms if t not in (0,1,-1)),key=lambda t:max(t.denominator,t.numerator));
        print('c/base rank/A quotient rank/least ordinary |m|',c,p.ellrank(eq)[:2],p.ellrank(ea)[:2],ordinary[:1]);
        if c==4 and ordinary:
            mm=ordinary[0]; ss=4*mm*(1-mm**2)/(1+mm**2)**2;kk=(mm**4-6*mm**2+1)/(1+mm**2)**2; xx=1+c*kk; yy=(xx-1)*(xx-ss)*(xx+ss);E=p.ellinit([0,-1,0,-ss*ss,ss*ss]);G=[xx,F(isqrt(yy.numerator),isqrt(yy.denominator))];assert p.ellisoncurve(E,G);print('c=4 special W order',p.ellorder(E,G),'at',mm)
    e=p.ellinit([0,-5,0,4,0]); print('constant displacement rank, torsion',p.ellrank(e)[:2],p.elltors(e))
if __name__=='__main__':symbolic(); examples()
