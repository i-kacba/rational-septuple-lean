from fractions import Fraction as F
import sys

import sympy as s
from cypari2 import Pari

from branch1 import B1, B2, S, l, A, C, fifths, check, regular_fourths, regular_fifths
from scout_formulas import is_sq, sqrtq

P = Pari()
t, x = s.symbols('t x')


def pari_poly(expr, variable):
    co = s.Poly(expr, variable).all_coeffs()
    return P.Pol([str(a) for a in co])


def quartic_model(expr):
    q = sqrtq(F(str(expr.subs(t,0))))
    assert q
    aa,bb,cc,dd,ee=[s.Poly(expr,t).nth(i) for i in range(4,-1,-1)]
    return (q,aa,bb,cc,dd,P.ellinit([0,str(cc),0,str(bb*dd-4*q*q*aa),str(q*q*bb**2+aa*dd**2-4*q*q*aa*cc)]))


def twin_candidates(S0, lam):
    c = F(str(C.subs(l,lam))) + S0
    if not c:
        return 'zero c'
    r = F(str((3*l*l+1).subs(l,lam)/(2*(l*l-1)).subs(l,lam)))
    ab = r*r-1
    if not is_sq(S0*S0-4*ab):
        return 'a,b do not split'
    a=(S0+sqrtq(S0*S0-4*ab))/2
    b=S0-a
    if not a*b or a==b or a==c or b==c or check([a,b,c]):
        return 'unrooted triple'
    d,e=regular_fourths(a,b,c)
    if any(not is_sq(u*v+1) for u,v in [(d,e)]):
        return 'unrooted twins'
    m,p=regular_fifths(a,b,d,e)
    vals=[a,b,c,d,e,m,p]
    if not all(vals) or len(set(vals))<7:
        return 'degenerate'
    return ('tuple',check(vals),vals)


def analyse(lam, height=5000):
    r = (3*lam*lam+1)/(2*(lam*lam-1))
    q0=(S+C.subs(l,lam))
    m,p=[s.cancel(f) for f in fifths(r,lam,S)]
    gates=[1+q0*p,1+m*p]
    a0=s.solve(p,S)[0]
    assert all(v.subs(S,a0)==1 for v in gates)
    A0=s.Poly(gates[0],S).nth(2)
    D0=s.diff(gates[0],S).subs(S,a0)
    slope=t+D0/2
    den=slope*slope-A0
    val=a0-2*t/den
    expr=s.cancel(gates[1].subs(S,val)*den**2)
    q,aa,bb,cc,dd,E=quartic_model(expr)
    Emin=P.ellminimalmodel(E)
    rank=P.ellrank(Emin)
    tors=P.elltors(Emin)
    print('lambda',lam,'quartic',s.factor(expr),'minimal',[str(Emin[i]) for i in range(5)],'rank',rank,'torsion',tors,flush=True)
    print('ellratpoints', len(P.ellratpoints(Emin,height)),flush=True)
    rootsets={F(str(a0)): twin_candidates(F(str(a0)),lam)}
    for v,w in P.hyperellratpoints(pari_poly(expr,t),height):
        v=F(str(v))
        if not den.subs(t,v):
            continue
        ss=F(str(val.subs(t,v)))
        rootsets[ss]=twin_candidates(ss,lam)
    rootsets[F(str(a0-0))]=twin_candidates(F(str(a0)),lam)
    if not rank[1]:
        for w0 in range(int(P.elltors(E)[0])):
            pts=[P.ellmul(E,torsion,w0) for torsion in P.elltors(E)[2]]
            allpts=[P([0])]
            for generator,order in zip(P.elltors(E)[2],P.elltors(E)[1]):
                allpts=[P.elladd(E,q,P.ellmul(E,generator,k)) for q in allpts for k in range(int(order))]
            break
        candidates={s.Rational(0)}
        for point in allpts:
            if len(point)==1:
                continue
            X,Y=[s.Rational(str(v)) for v in point]
            lhs=X**2-4*q*q*aa
            rhs=2*q*Y+dd*X+2*q*q*bb
            if lhs:
                candidates.add(rhs/lhs)
            elif not rhs:
                checkexpr=(X*t*t-dd*t-2*q*q)**2-4*q*q*expr
                candidates.update(s.polys.polytools.ground_roots(checkexpr,t))
        for v in candidates:
            if not den.subs(t,v) or not is_sq(F(str(expr.subs(t,v)))):
                continue
            ss=F(str(val.subs(t,v)))
            rootsets[ss]=twin_candidates(ss,lam)
    print('lift results',rootsets,flush=True)


if __name__=='__main__':
    for val in sys.argv[1:] or ['2','1/2','3/2','3','2/3']:
        analyse(s.Rational(val))
