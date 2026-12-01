from fractions import Fraction as F
from itertools import combinations
import sys

import sympy as s
from cypari2 import Pari

P=Pari()
w=s.symbols('w')
t=(4*w+3)/(2*(1-w*w))
H=2*t*t-3*t+2
beta=(2-t)/2
B=H*(2*t-1)/t
F0=1+(t-2)*H/(2*t)
names=[0,s.cancel(-beta*B),s.cancel(-F0)]
# First clear all polynomial denominator powers by a square, then clear small constant denominators.
D=1
for p in {f for z in names[1:] for f,e in s.factor_list(s.denom(z),w)[1]}:
    mult=max(next((e for g,e in s.factor_list(s.denom(z),w)[1] if g==p),0) for z in names[1:])
    D*=p**((mult+1)//2)
D*=s.ilcm(*(s.denom(coef) for z in names if z for coef in s.Poly(s.cancel(z*D**2),w).all_coeffs()))
roots=[s.factor(z*D**2) for z in names]
products=[s.factor((u-v)*(u-z)) for u,v,z in [roots,roots[1:]+roots[:1],roots[2:]+roots[:2]]]


def squareclass(q):
    q=F(str(q))
    if not q:
        raise ZeroDivisionError()
    nf=P.factor(abs(q.numerator*q.denominator))
    return ({-1} if q<0 else set()) | {int(p) for p,e in zip(*nf) if int(e)%2}


def condition(pol, w0):
    constant,fs=s.factor_list(pol,w)
    scalars={-1,*[int(p) for p in P.factor(int(abs(constant)))[0]]}
    basis={}
    for f,_ in fs:
        cls=squareclass(f.subs(w,w0))-scalars
        while cls:
            p=max(cls)
            if p not in basis:
                basis[p]=cls
                break
            cls^=basis[p]
        if not cls:
            return False
    return True


def fibre(w0):
    a,b=[s.Rational(v.subs(w,w0)) for v in roots[1:]]
    if not a*b or a==b:
        return None
    E=P.ellminimalmodel(P.ellinit([0,str(-a-b),0,str(a*b),0]))
    return E


if __name__=='__main__':
    print('roots',roots,flush=True)
    print('factor degrees',[(s.factor_list(p,w)[0],[(str(f),int(e)) for f,e in s.factor_list(p,w)[1]]) for p in products],flush=True)
    w0=s.Rational(-24,25)
    E=fibre(w0)
    print('known',w0,[condition(p,w0) for p in products], 'rank',P.ellrank(E),'tors',P.elltors(E)[1],flush=True)
    w0=s.Rational(8,5)
    assert all(condition(p,w0) for p in products)
    for p in products:
        c,fs=s.factor_list(p,w)
        killed={-1,*[int(q) for q in P.factor(abs(int(c)))[0]]}
        print('injective factors modulo',sorted(killed),[(str(f),sorted(squareclass(f.subs(w,w0))-killed)) for f,e in fs],flush=True)
    E=fibre(w0)
    e=P.ellrank(E); tors=P.elltors(E)
    assert list(e[:2])==[0,0] and list(tors[1])==[2,2]
    print('injective parameter',w0,'t',t.subs(w,w0),'minimal',[str(c) for c in E[:5]],'rank',e,'torsion',tors,flush=True)

