# Reflected septuple {tau, a, -1/a, x_P, io(x_P), x_Q, io(x_Q)}; f strong, s=2f/(1+f^2), k=(1-f^2)/(1+f^2), tau=s/k,
# zero pair a=(s+1)/k, -1/a=(s-1)/k. E: Y^2=(X-1)(X-s)(X+s); P in P0+2E(Q), P0=(0,s); x=(s^2-X)/(s k).
import sys, itertools, json
from fractions import Fraction as F
from math import isqrt
import cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
def sq(q): return q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
def fr(g): return F(int(pari.numerator(g)), int(pari.denominator(g)))
def run(f, N):
    s=2*f/(1+f*f); k=(1-f*f)/(1+f*f); tau=s/k
    io=lambda x:(tau-x)/(1+tau*x)
    A=F(1,1)
    # (X-1)(X^2-s^2) = X^3 - X^2 - s^2 X + s^2
    E=pari.ellinit([0,-1,0,pari(f"{-(s*s)}"),pari(f"{s*s}")])
    rk=pari.ellrank(E)
    gens=list(rk[3]); r=int(rk[0])
    tors=pari.elltors(E)
    T=[pari([0])]+list(tors[2])
    # all torsion points: span of tors generators
    tg=list(tors[2]); tc=[int(c) for c in tors[1]]
    torsall=[]
    for coeffs in itertools.product(*[range(c) for c in tc]):
        Pt=pari([0])
        for c,g in zip(coeffs,tg): Pt=pari.elladd(E,Pt,pari.ellmul(E,g,c))
        torsall.append(Pt)
    P0=pari([0,pari(f"{s}")])
    pts={}
    for ns in itertools.product(range(-N,N+1),repeat=len(gens)):
        R=pari([0])
        for n,g in zip(ns,gens): R=pari.elladd(E,R,pari.ellmul(E,g,n))
        for t in torsall:
            P=pari.elladd(E,P0,pari.ellmul(E,pari.elladd(E,R,t),2))
            if len(P)<2: continue
            X=fr(P[0]); x=(s*s-X)/(s*k)
            if x==0 or 1+tau*x==0: continue
            pts[x]=1
    xs=list(pts)
    S0=[tau,(s+1)/k,(s-1)/k]
    good=[]
    for x in xs:
        y=io(x)
        if x in S0 or y in S0 or x==y: continue
        Q=S0+[x,y]
        if all(sq(p*q+1) for p,q in itertools.combinations(Q,2)): good.append(x)
    hits=[]; near=0
    for x1,x2 in itertools.combinations(good,2):
        if x2==io(x1): continue
        c1=sq(1+x1*x2); c2=sq(1+tau*(x1+x2)-x1*x2)
        if c1 and c2:
            S=S0+[x1,io(x1),x2,io(x2)]
            ok=len(set(S))==7 and all(z!=0 for z in S) and all(sq(p*q+1) for p,q in itertools.combinations(S,2))
            hits.append(([str(z) for z in S],ok))
        elif c1 or c2: near+=1
    return r,len(xs),len(good),near,hits
if __name__=='__main__':
    qlo,qhi,PM,N=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    # strong f: f=2m/(1-m^2), m=p/q
    seen=set()
    for q in range(qlo,qhi):
        for p in range(1,PM):
            from math import gcd
            if gcd(p,q)!=1 or p==q: continue
            m=F(p,q); f=abs(2*m/(1-m*m))
            if f==1 or f in seen or 1/f in seen: continue
            seen.add(f)
            try:
                r,n,g,near,hits=run(f,N)
            except Exception as e:
                print(json.dumps({'f':str(f),'err':str(e)[:100]}),flush=True); continue
            print(json.dumps({'f':str(f),'rank':r,'pts':n,'good':g,'near':near,'hits':hits}),flush=True)
