# Paper-75 design: fibre E_q0 = {p : D(1+q0^2p^2), D(p^2+q0^2) squares}, D=1+q0^2.
# Sextuple {a,-1/a,x(ap),x(q0),x(1/(p q0)),x(1/q0)}, a = w/(p q0), needs coupling D(1+a^2) square.
# Test whether the coupling holds identically / on cosets along w = eps*P + T (group law).
import sys, itertools
from fractions import Fraction as Fr
import sympy
from ecq import Quartic, pari, issq, sqrtq
s=sympy.symbols('s')
def fibre(q0):
    q0=Fr(q0); D=1+q0*q0
    N=q0*(s*s-1)-2*s; Den=s*s-1+2*q0*s
    poly=sympy.Poly(sympy.expand(D*(N**2+q0**4*Den**2)),s)
    co=[Fr(str(c)) for c in poly.all_coeffs()]
    Q=Quartic(q0*D,co[1],co[2],co[3],co[4])
    def pval(P):
        uv=Q.to_uv(P)
        if uv is None: return None
        u=uv[0]; den=q0*(u*u-1+2*q0*u)
        if den==0: return None
        return (q0*(u*u-1)-2*u)/den
    return Q,D,pval
def xl(a,t): return (a*a-t*t)/(a*(1+t*t))
def run(q0,B=4):
    q0=Fr(q0); Q,D,pval=fibre(q0); E=Q.E
    r=pari.ellrank(E); gens=list(r[3]); rk=int(r[0])
    if not gens: return None
    tors=pari.elltors(E); tp=list(tors[2]) if int(tors[0])>1 else []
    T=[pari('[0]')]
    for gt in tp:
        o=int(pari.ellorder(E,gt)); T=[pari.elladd(E,t0,pari.ellmul(E,gt,k)) for t0 in T for k in range(o)]
    pts=[]
    for co in itertools.product(range(-B,B+1),repeat=min(len(gens),2)):
        P=pari('[0]')
        for cc,G in zip(co,gens):
            if cc: P=pari.elladd(E,P,pari.ellmul(E,G,cc))
        pts.append(P)
    shifts=list(T)+[pari.elladd(E,t0,g) for t0 in T for g in gens[:2]]
    out=[]
    for si,Tsh in enumerate(shifts):
        for eps in (1,-1):
            good=tot=0
            for P in pts:
                Pt=[pari.elladd(E,P,t0) for t0 in T]
                for P1 in Pt:
                    W=pari.elladd(E,pari.ellmul(E,P1,eps),Tsh)
                    p=pval(P1); w=pval(W)
                    if p in (None,0) or w in (None,0): continue
                    a=w/(p*q0)
                    if a==0: continue
                    tot+=1
                    if issq(D*(1+a*a)):
                        good+=1
            out.append((si<len(T),eps,good,tot))
    return rk,out
if __name__=='__main__':
    for q0 in [Fr(x) for x in sys.argv[1:]]:
        res=run(q0)
        if res is None: print(q0,'rank0'); continue
        rk,out=res
        hi=[o for o in out if o[2]>0]
        print('q0',q0,'rank',rk,'shift-tests',len(out),'with any coupling hit:',hi[:12],flush=True)
