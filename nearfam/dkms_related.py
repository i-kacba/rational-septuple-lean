from fractions import Fraction as F
from itertools import combinations
from math import ceil
import sympy as s
from cypari2 import Pari

P=Pari()
t,u,v=s.symbols('t u v')


def minimal_root_degrees(root_fns):
    e1,e2,e3=map(s.cancel,root_fns)
    roots=list(map(s.cancel,(e2-e1,e3-e1)))
    d=1
    for p in {f for z in roots for f,e in s.factor_list(s.denom(z),t)[1]}:
        mult=max(next((e for g,e in s.factor_list(s.denom(z),t)[1] if g==p),0) for z in roots)
        d*=p**((mult+1)//2)
    roots=[s.cancel(e*d*d) for e in roots]
    both=s.gcd(*roots)
    d=s.prod(p**(e//2) for p,e in s.factor_list(both,t)[1])
    e,f=[s.factor(s.cancel(e/d**2)) for e in roots]
    assert all(k==1 for p,k in s.factor_list(s.gcd(e,f),t)[1])
    degree=ceil(max(s.degree(e,t),s.degree(f,t))/2)
    c4=16*(e*e-e*f+f*f)
    discrim=16*(e*f*(e-f))**2
    j=s.factor(s.cancel(c4**3/discrim))
    print('DKMS model e, f',e,f,flush=True)
    print('root degrees',[s.degree(x,t) for x in (e,f,e-f)],'finite discrim degree',s.degree(discrim,t),'infinity',12*degree-s.degree(discrim,t),'chi',degree,'nonconstant j',t in j.free_symbols,flush=True)
    assert degree>2 and t in j.free_symbols


strong_curve=3*u**4*v**4-8*u**4*v**3+6*u**4*v**2-u**4-8*u**3*v**4+4*u**3*v**3-8*u**3*v**2+12*u**3*v+6*u*u*v**4-8*u*u*v**3+4*u*u*v*v+8*u*u*v+6*u*u+12*u*v**3+8*u*v*v+4*u*v+8*u-v**4+6*v*v+8*v+3


def strongF1(u,v):
    return 2*u/(u*u-1),2*v/(v*v-1),2*(u*u-1)*(v*v-1)/(u*v-u-v-1)**2


def j_of_triple(a,b,c):
    e1=a*b-b*c; e2=a*c-b*c
    return 256*(e1*e1-e1*e2+e2*e2)**3/(e1*e2*(e1-e2))**2


def compare_j():
    u0,v0=F(-119,128),F(-135,169)
    values=strongF1(u0,v0)
    assert strong_curve.subs({u:1/u0,v:-v0})==0
    assert strongF1(1/u0,-v0)==tuple(-x for x in values)
    q=101
    pol=s.Poly(strong_curve,u,v)
    nu,nv=s.diff(strong_curve,u),s.diff(strong_curve,v)
    residues={}
    for i in range(q):
        for j in range(q):
            if not all([i*i%q!=1,j*j%q!=1,(i*j-i-j-1)%q]):
                continue
            if pol.eval({u:i,v:j})%q:
                continue
            if not (nu.subs({u:i,v:j})%q or nv.subs({u:i,v:j})%q):
                continue
            abc=strongF1(P.Mod(i,q),P.Mod(j,q))
            if len(set(map(str,abc)))!=3 or not all(abc):
                continue
            inv=int(j_of_triple(*abc))
            residues.setdefault(inv,(i,j))
            if len(residues)>=2:
                print('DKP strong pair nonconstant j modulo',q,'finite field points',residues,flush=True)
                print('alternative-model illustration and its negative via (1/u,-v)',(u0,v0),(1/u0,-v0),values,flush=True)
                return
    raise ValueError('no pair with distinct residues')


if __name__=='__main__':
    g=t*t-6*t+1; h=t*t+6*t+1
    ab=3*(t-1)**2*h/g**2; ac=3*(t+1)**2*g/h**2; bc=g*h/(36*t*t)
    minimal_root_degrees([-ab,-ac,-bc])
    compare_j()
    E=P.ellinit([0,10,0,9,0]); cells=P.elltors(E)
    tor=[P([0])]
    for g,k in zip(cells[2],cells[1]):
        tor=[P.elladd(E,z,P.ellmul(E,g,i)) for i in range(int(k)) for z in tor]
    print('equal products p=q=3 M=9',P.ellrank(E),cells,'abscissas',sorted({F(str(z[0])) for z in tor if len(z)==2}),flush=True)
