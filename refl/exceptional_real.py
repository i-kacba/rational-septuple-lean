"""Find and certify ordinary real reflected points with a rational Newton box."""
from exceptional_reflection import *
import numpy as np
import sympy as s
from fractions import Fraction as Fr
from math import prod
from itertools import combinations
from functools import lru_cache
X=s.symbols('a b c'); T=s.symbols('t')
@lru_cache(None)
def polys(idx,t):
    U=[(t,1)];
    for v in X:U.extend([(v,1),(t-v,1+t*v)])
    A=[U[j] for j in ALL_MARKS[idx][1]]; E=[s.Integer(1)]
    for n,d in A:E=[d*a+n*b for a,b in zip(E+[0],[0]+E)]
    H=s.Poly((E[1]-(E[5] if len(E)==6 else 0))**2-4*E[0]*(E[0]+E[2]+E[4]),*X);H=H.clear_denoms()[1].primitive()[1];return H
def evaluate(P,z):return sum(int(c)*prod(a**e for a,e in zip(z,E)) for E,c in P.terms())
def certified(pol,J,v,t):
    def vals(x):
        L=[t]
        for a in x:L.extend([a,(t-a)/(1+t*a)])
        return L
    vv=tuple(s.Rational(float(a)).limit_denominator(10**14) for a in v);precision=256;B=2**precision
    for i in range(4):
        jac=s.Matrix([[evaluate(C,vv) for C in row] for row in J]);err=s.Matrix([evaluate(P,vv) for P in pol]);change=jac.inv()*err;vv=tuple(s.Rational(round((a-aa)*B),B) for a,aa in zip(vv,change))
    jac=s.Matrix([[evaluate(C,vv) for C in row] for row in J]);inv=jac.inv();N=max(sum(abs(e) for e in inv.row(i)) for i in range(3));eps=s.Rational(1,2**180);M=max([1,*[abs(z)+eps for z in vv]])
    L=max(sum(abs(c)*sum(E)*(sum(E)-1)*M**max(sum(E)-2,0) for E,c in P.terms()) for P in pol)
    err=max(abs(evaluate(P,vv)) for P in pol);y=vals(vv)
    if not (N*err<eps/2 and N*L*eps<1/2):return
    # Every coordinate lies between its two endpoint images because the mate is monotone.
    I=[(t,t)];
    for a in vv:
        lo=a-eps;hi=a+eps
        if (1+t*lo)*(1+t*hi)<=0:return
        I.extend([(lo,hi),((t-hi)/(1+t*hi),(t-lo)/(1+t*lo))])
    if any(lo*hi<=0 for lo,hi in I):return
    for A,D in combinations(I,2):
        if max(A[0],D[0])<=min(A[1],D[1]) or 1+min(x*y for x in A for y in D)<=0:return
    return dict(t=str(t),centre=list(map(str,vv)),radius='1/2^180')
def try_real(row,t,rng):
    pol=[polys(i,t) for i in row];J=[[P.diff(v) for v in X] for P in pol];func=s.lambdify(X,[P.as_expr() for P in pol]+[G.as_expr() for r in J for G in r],'numpy',cse=True);n=100
    t0=float(t);h=(1+t0*t0)**.5;V=rng.uniform(t0-h,t0+h,(3,n))
    done=set()
    for k in range(50):
        with np.errstate(all='ignore'):
            q=[np.broadcast_to(g,(n,)) for g in func(*V)];Fq=np.array(q[:3]).T;DM=np.array(q[3:]).reshape(3,3,n).transpose(2,0,1);det=np.linalg.det(DM);keep=np.isfinite(det)&(np.abs(det)>1e-16);step=np.zeros_like(V);step[:,keep]=np.linalg.solve(DM[keep],Fq[keep,:,None])[:,:,0].T
            good=np.flatnonzero(keep&(np.max(abs(step),axis=0)<1e-9))
            for j in good:
                v=V[:,j];tag=tuple(np.round(v,6))
                if tag in done:continue
                done.add(tag);vs=[t0,*[x for a in v for x in (a,(t0-a)/(1+t0*a))]]
                if min(abs(a) for a in vs)<1e-5 or min(abs(a-b) for a,b in combinations(vs,2))<1e-5 or min(1+a*b for a,b in combinations(vs,2))<1e-5:continue
                cert=certified(pol,J,v,t)
                if cert:return cert
            V-=step/np.maximum(1,np.max(np.abs(step),axis=0)/(1+h));
            reset=(~keep)|(np.max(np.abs(V),axis=0)>10+8*h);V[:,reset]=rng.uniform(t0-h,t0+h,(3,np.count_nonzero(reset)))
def main():
    data=json.loads(Path('exceptional_jet_rows.json').read_text());rng=np.random.default_rng(20261130);rs=[r for r in data if r['Cinc']==0 and r['smooth_boundary'] is None];out={}
    for r in rs:
        for t in (s.Rational(3,4),s.Rational(24,7),s.Rational(7,24),s.Rational(4,3),s.Rational(12,5)):
            cert=try_real(r['key'],t,rng)
            if cert:out[','.join(map(str,r['key']))]=cert;break
        print(r['key'],bool(cert),flush=True);Path('exceptional_real.json').write_text(json.dumps(out))
if __name__=='__main__':main()
