from itertools import combinations
from fractions import Fraction as F
import sympy as s

from census import is_sq, check
from extras import p148

t,X=s.symbols('t X')
H=2*t*t-3*t+2
L=(H/t-X)/2
forms=[X,(H+(2-t)*X)/2, X/(2*H)+(2*t-1)/(2*t),1+(t-2)*L,X+L*(H/t)*(2-1/t)]

def domain(p):
    n,d=s.fraction(s.cancel(p))
    return sorted(set(s.polys.polytools.ground_roots(n,t)) | set(s.polys.polytools.ground_roots(d,t)))


def main():
    num=[s.Poly(s.fraction(s.cancel(p))[0],X) for p in forms]
    exc=set()
    for (i,p),(j,q) in combinations(enumerate(num),2):
        v=s.factor(p.resultant(q))
        cand=domain(v)
        exc.update(cand)
        print(i,j,v,'rational exceptional',cand,flush=True)
    for i,p in enumerate(num):
        print('leading',i,p.LC(),flush=True)
        exc.update(domain(p.LC()))
    print('rational candidates',sorted(exc),flush=True)
    for v in sorted(exc):
        print(v,'source q^2', (H/2).subs(t,v),'is_square',is_sq(F(str((H/2).subs(t,v)))),'forms',[s.factor(q.subs(t,v)) for q in forms],flush=True)
    t0=F(-75,14); q0=F(43,7); K0=F(559,138)
    # On the conic q^2=(2t^2-3t+2)/2 choose w=(q-1)/t.
    w=(q0-1)/t0
    data=p148(w,K0)
    assert check(data)==[(2,4)]
    print('AS025 return',w,data,flush=True)


if __name__=='__main__':
    main()
