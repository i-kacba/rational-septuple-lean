# Free quintuples {a,-1/a,c,d,e} with d from the elliptic curve of neighbours of c (group points),
# then Dujella extensions of {a,c,d,e} and {-1/a,c,d,e}; test the single missing condition.
import sys, itertools, random
from fractions import Fraction as Fr
from math import gcd
from ecq import Quartic, pari, issq, sqrtq
def xl(a,t): return (a*a-t*t)/(a*(1+t*t))
def phi(a,n): return (a*(n*n-1)-2*n)/(n*n-1+2*a*n)
def duj(Q):
    a1,a2,a3,a4=Q
    M=a1*a2*a3*a4
    if M==1: return []
    s=sum(Q); t3=a1*a2*a3+a1*a2*a4+a1*a3*a4+a2*a3*a4
    R=Fr(1)
    for x,y in itertools.combinations(Q,2):
        v=x*y+1
        if not issq(v): return []
        R*=sqrtq(v)
    return [(s*(M+1)+2*t3+2*R)/(M-1)**2,(s*(M+1)+2*t3-2*R)/(M-1)**2]
def H(q): return max(abs(q.numerator),q.denominator)
def run(a,gam,B):
    a=Fr(a); gam=Fr(gam)
    c=xl(a,gam); c0=a-1/a
    k=(1+a*a)*(1+gam*gam)
    if not issq(k): return []
    d0=a*sqrtq(k)
    # quartic in n: (1+a^2)[a^2 (n^2-1+2an)^2 + gam^2 (a(n^2-1)-2n)^2]
    import sympy
    n=sympy.symbols('n')
    poly=sympy.Poly(sympy.expand((1+a*a)*(a*a*(n*n-1+2*a*n)**2+gam*gam*(a*(n*n-1)-2*n)**2)),n)
    co=[Fr(str(cf)) for cf in poly.all_coeffs()]
    Q=Quartic(d0,co[1],co[2],co[3],co[4])
    E=Q.E
    r=pari.ellrank(E); gens=list(r[3])
    if not gens: return []
    tors=pari.elltors(E); tp=list(tors[2]) if int(tors[0])>1 else []
    T=[pari('[0]')]
    for gt in tp:
        o=int(pari.ellorder(E,gt)); T=[pari.elladd(E,t0,pari.ellmul(E,gt,kk)) for t0 in T for kk in range(o)]
    res=[]
    seen=set()
    for co_ in itertools.product(range(-B,B+1),repeat=len(gens)):
        P=pari('[0]')
        for cc,G in zip(co_,gens):
            if cc: P=pari.elladd(E,P,pari.ellmul(E,G,cc))
        for t0 in T:
            uv=Q.to_uv(pari.elladd(E,P,t0))
            if uv is None: continue
            u=uv[0]
            den=u*u-1+2*a*u
            if den==0: continue
            dl=phi(a,u); d=xl(a,dl)
            if d in seen or d in (0,c,a,-1/a): continue
            seen.add(d)
            if c*d+1==0: continue
            assert issq(c*d+1) and issq(a*d+1) and issq(1-d/a)
            e=(c0-c-d)/(1+c*d)
            if e in (0,c,d,a,-1/a): continue
            for f in duj([a,c,d,e]):
                if f in (0,c,d,e,a,-1/a): continue
                ok=issq(1-f/a)
                res.append(('A',ok,H(f)))
                if ok: print('SEXTUPLE-A',a,c,d,e,f,flush=True)
            for f in duj([-1/a,c,d,e]):
                if f in (0,c,d,e,a,-1/a): continue
                ok=issq(1+a*f)
                res.append(('B',ok,H(f)))
                if ok: print('SEXTUPLE-B',a,c,d,e,f,flush=True)
    return res
if __name__=='__main__':
    random.seed(int(sys.argv[1]))
    tot=0;hits=0
    for trial in range(int(sys.argv[2])):
        a=Fr(random.randint(2,40),random.randint(1,40))
        if a==1: continue
        # gam in G_k: phi(a, m) for random m
        m=Fr(random.randint(-20,20),random.randint(1,20))
        if m*m-1+2*a*m==0: continue
        gam=phi(a,m)
        try:
            res=run(a,gam,2)
        except Exception as ex:
            print('ERR',a,gam,repr(ex)); continue
        tot+=len(res); hits+=sum(1 for r in res if r[1])
    print('tested',tot,'hits',hits)
