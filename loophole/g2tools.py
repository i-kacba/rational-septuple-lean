from fractions import Fraction as Fr
from ecq import Quartic, pari, issq, sqrtq
def g(n): n=Fr(n); return (n*n-2*n-1)/(n*n+2*n-1)
def inG2(t): t=Fr(t); return issq((1+t*t)/2)
def quartic_for(a):
    a=Fr(a); s=(a*a+1)/2; d=sqrtq(s); t=2*(a*a-1)
    return Quartic(d,t,2*s,-t,s)
def points(Q,B,rankeffort=None):
    E=Q.E
    r=pari.ellrank(E)
    gens=list(r[3]); rk=int(r[0]); rk_up=int(r[1])
    tors=pari.elltors(E)
    tp=list(tors[2]) if int(tors[0])>1 else []
    # torsion group elements
    T=[pari('[0]')]
    for gt in tp:
        newT=[]
        o=int(pari.ellorder(E,gt))
        for t0 in T:
            for k in range(o):
                newT.append(pari.elladd(E,t0,pari.ellmul(E,gt,k)))
        T=newT
    import itertools
    pts=[]
    rng=range(-B,B+1)
    for co in itertools.product(rng,repeat=len(gens)):
        P=pari('[0]')
        for cc,G in zip(co,gens):
            if cc: P=pari.elladd(E,P,pari.ellmul(E,G,cc))
        for t0 in T:
            pts.append(pari.elladd(E,P,t0))
    return rk,rk_up,gens,pts
