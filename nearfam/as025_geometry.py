from math import ceil
import sympy as s

from as025_sections import w,t,H,beta,B,F0

def model(lead,const):
    roots=[s.cancel(-lead*B),s.cancel(-const)]
    d=1
    for p in {f for z in roots for f,e in s.factor_list(s.denom(z),w)[1]}:
        mult=max(next((e for g,e in s.factor_list(s.denom(z),w)[1] if g==p),0) for z in roots)
        d*=p**((mult+1)//2)
    roots=[s.cancel(e*d*d) for e in roots]
    both=s.gcd(*roots)
    d=s.prod(p**(e//2) for p,e in s.factor_list(both,w)[1])
    e,f=[s.factor(s.cancel(e/d**2)) for e in roots]
    assert s.degree(s.gcd(e,f),w)>=0 and all(k==1 for p,k in s.factor_list(s.gcd(e,f),w)[1])
    L=ceil(max(s.degree(e,w),s.degree(f,w))/2)
    c4=16*(e*e-e*f+f*f)
    Delta=16*(e*f*(e-f))**2
    assert s.degree(Delta,w)<12*L+1
    j=s.cancel(c4**3/Delta)
    assert w in j.free_symbols
    print('root degrees',s.degree(e,w),s.degree(f,w),s.degree(e-f,w),'minimal discriminant',s.degree(Delta,w),'+',12*L-s.degree(Delta,w),'at infinity; chi',L,flush=True)
    assert L>2
    return e,f


if __name__=='__main__':
    G0=H**2*(2*t-1)/(2*t**3)
    G1=1-H*(2*t-1)/(2*t**2)
    for name,lead,const in [('seed',beta,H/2),('F',beta,F0),('G',G1,G0)]:
        print(name,flush=True)
        model(lead,const)
    for label,x in [('zero source spoke',-B),('zero failed spoke',-F0/beta)]:
        n,d=s.fraction(s.cancel(x))
        fs=s.factor_list(n*d,w)[1]
        assert any(k%2 for p,k in fs)
        print('torsion cannot lift',label,s.factor(x),flush=True)
