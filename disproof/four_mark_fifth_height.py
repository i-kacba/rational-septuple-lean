"""Exhaust the genus-two quotient up to a height on its hyperelliptic abscissa, with the original fibres."""
from fractions import Fraction
from math import isqrt, lcm
from cypari2 import Pari
from flint import fmpz_mpoly as poly, fmpz_mpoly_ctx as ctx
import sympy as sp
from four_mark_omission_fifth import fifth_plane, hyperelliptic

HEIGHT = 10**6


def square_root(q):
    if q<0 or isqrt(q.numerator)**2!=q.numerator or isqrt(q.denominator)**2!=q.denominator:
        return None
    return Fraction(isqrt(q.numerator),isqrt(q.denominator))


def check_parents(t,B):
    if t in (0,-1):
        return 'zero product or zero edge'
    A = (t*t*B*B+(6*t+4)*B-(3+4*t))/(4*(t+1)**3)
    if not square_root(A):
        return 'zero or nonsquare scale'
    S = A-B
    D = square_root(S*S-4*t*A)
    if not D:
        return 'shared pair nonsplit or repeated'
    a = square_root(A)
    b,c = (S+D)/(2*a),(S-D)/(2*a)
    if len({a,b,c})<3 or any(square_root(1+u*v) in (None,0) for u,v in ((a,b),(a,c),(b,c))):
        return 'invalid base triple'
    E1 = 2*S-A
    E2 = S*S-A*(12+4*t+6/t)-A*E1
    E3 = A*S*(6*t+4)/t**2-A*E2
    p=Pari();x=p('x')
    ys = [Fraction(str(v))/a for v in p.nfroots(None,x**3-p(str(E1))*x**2+p(str(E2))*x-p(str(E3)))]
    if len(set(ys+[a,b,c]))!=6 or any(v==0 for v in ys):
        return 'three other entries nonsplit, repeated or zero'
    raise AssertionError(('remaining six entries',a,b,c,ys,t,B))


def main():
    p=Pari();p.default('nbthreads',1);p.allocatemem(128<<20,512<<20,silent=True)
    T,g,adj=hyperelliptic()
    ring=ctx.get(('b','t','s'));b,t,s=ring.gens()
    def convert(h,names):
        a=sp.Poly(h,*names)
        return ring.from_dict({(j,i,0):int(c) for (i,j),c in a.terms()})
    F=convert(fifth_plane(),sp.symbols('t B'))
    scale=lcm(*(int(q.q) for h in adj for q in sp.Poly(h,*sp.symbols('u z')).coeffs()))
    H,D=[convert(scale*h,sp.symbols('u z')) for h in adj]
    cuts=F.resultant(H-s*D,'b').factor()[1]
    mixed=[v for v,_ in cuts if v.degrees()[1]>0 and v.degrees()[2]>0]
    assert len(mixed)==1
    def rational_roots(h):
        return [Fraction(str(z)) for z in p.nfroots(None,h)]
    def at(f,centres):
        subs={var:p(str(num)) for var,num in centres.items()}
        g=p(str(f))
        for var,num in subs.items():g=g.subst(var,num)
        return g
    candidates=set()
    poles=F.resultant(D,'b')
    candidates.update(rational_roots(at(poles,{})))
    for v,_ in cuts:
        if v.degrees()[2]==0:
            candidates.update(rational_roots(at(v,{})))
        elif v.degrees()[1]==0:
            for x in rational_roots(at(v,{})):
                q=F.resultant(H*x.denominator-x.numerator*D,'b')
                assert q
                candidates.update(rational_roots(at(q,{})))
    raw=p.hyperellratpoints(p(str(g)).subst('s','x'),HEIGHT)
    xs={Fraction(str(pair[0])) for pair in raw}
    for x in xs:
        q=at(mixed[0],{'s':x})
        assert q
        candidates.update(rational_roots(q))
    pairs=[]
    for tau in sorted(candidates):
        f=at(F,{'t':tau})
        assert f
        for beta in rational_roots(f):
            pairs.append((str(tau),str(beta),check_parents(tau,beta)))
    from collections import Counter
    print('H(s)',HEIGHT,'affine points',len(raw),'distinct s',len(xs),'candidate t',len(candidates),
          'affine (t,B)',len(pairs),'remaining 0',Counter(v for _,_,v in pairs),flush=True)
    return pairs


if __name__=='__main__':
    main()
