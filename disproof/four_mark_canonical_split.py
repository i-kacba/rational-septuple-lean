"""Two simple genus-two Jacobians of rank two in the canonical genus-four Jacobian."""
import json
from itertools import combinations
from pathlib import Path

import sympy as sp
from cypari2 import Pari

from four_mark_ranks import local_data, span, reduce_mask, xor_columns

ROOT = Path(__file__).resolve().parents[1]


def canonical_towers():
    a,b,c,d=variables=sp.symbols('a b c d')
    data=json.loads((ROOT/'disproof/four_mark_canonical.json').read_text())
    Q,C=[sp.sympify(data[name]) for name in ('quadric','cubic')]
    V=sp.Matrix([[-24,3,-4,-1],[-8,-10,-12,4],[52,-21,14,4],[88,-18,4,20]])/16
    N=sp.Matrix([[1,-1,-2,-1],[2,-4,-6,4],[-7,8,-1,4],[-6,-4,2,4]])
    def pull(F,M):
        return sp.expand(F.subs(dict(zip(variables,M*sp.Matrix(variables))),simultaneous=True))
    assert V*V==sp.eye(4) and N.det() and V*N==N*sp.diag(1,1,-1,-1)
    assert pull(Q,V)==Q and sp.expand(16*(pull(C,V)-C)+(232*a+13*b+36*c+d)*Q)==0
    q=sp.Poly(pull(Q,N),*variables).clear_denoms()[1].primitive()[1].as_expr()
    h=sp.Poly(pull(C+pull(C,V),N),*variables).clear_denoms()[1].primitive()[1].as_expr()
    q0=q.subs({c:0,d:0});h0=h.subs({c:0,d:0})
    assert q-q0==c*c+4*c*d-d*d and q0==-4*a*a+10*a*b-5*b*b
    cut=sp.Poly(((q-q0)*h0-(h-h0)*q0).subs({b:1,d:1}),c)
    u,v,w=[sp.cancel(i/100) for i in cut.all_coeffs()]
    f=sp.expand(v**2-4*u*w)
    assert f==16*a**6-160*a**5+592*a**4-1048*a**3+936*a**2-400*a+65
    # In the quadratic algebra of c/d, the scale d²/b² is -q0/(z²+4z-1).
    K=sp.QQ.frac_field(a)
    M=sp.Poly(u*c*c+v*c+w,c,domain=K)
    A=sp.Poly(-q0.subs(b,1),c,domain=K) * sp.Poly(c*c+4*c-1,c,domain=K).invert(M)%M
    m,n=A.all_coeffs()
    trace=sp.factor(2*n-m*v/u)
    norm=sp.factor(n*n-m*n*v/u+m*m*w/u)
    assert norm==sp.factor(u**2/(4*(a*a+a-1)))
    # k²=a²+a-1, parametrized by k=a+t. Square the sum of the two conjugate scales.
    t=sp.Symbol('t')
    x=(t*t+1)/(1-2*t)
    value=sp.cancel(trace.subs(a,x)+u.subs(a,x)/(x+t))
    square=(2*t+1)/(2*(2*t-1)*(t*t-t-1))
    g=sp.cancel(value/square**2)
    assert g==4*t**6+56*t**5+204*t**4+172*t**3+56*t**2-24*t+1
    X=sp.Symbol('x')
    return [sp.expand(4*f.subs(a,X/2+1)),sp.expand(16*g.subs(t,X/2))]


def partition_resolvent(p,f):
    """Pairs of complementary triple sums, centered and squared."""
    triples=list(combinations(range(6),3))
    mat=p.matrix(20,20)
    for j,I in enumerate(triples):
        for k,v in enumerate(I):
            for a in range(6):
                J=(*I[:k],a,*I[k+1:])
                if len(set(J))!=3:continue
                coeff=int(a==v+1) if v!=5 else -int(f.polcoef(a))
                mat[triples.index(tuple(sorted(J))),j]+=coeff*(-1)**sum(u>w for i,u in enumerate(J) for w in J[i+1:])
    g=(2*mat+int(f.polcoef(5))*p.matid(20)).charpoly()
    H=p.Polrev([g.polcoef(i) for i in range(0,21,2)])
    assert H.subst('x',p('x^2'))==g and H.poldisc()
    return H


def rank_two(p,f,rational_x):
    bad=(2,5,521)
    assert {int(q) for q in p.factor(f.poldisc().abs())[0]}==set(bad)
    assert f.pollead()==1 and int(p.polgalois(f)[0])==720
    H=partition_resolvent(p,f)
    K,theta=p.polredabs(f,1);N=p.nfinit(K);B=p.bnfinit(K,1)
    assert B.bnf_get_no()==1 and p.bnfcertify(B) and not f.subst('x',theta)
    dat={q:local_data(p,N,q) for q in bad}
    S=[ideal for ideals,_,_ in dat.values() for ideal in ideals]
    units=[p.Mod(u,K) for u in [*B.bnf_get_fu(),B.bnf_get_tu()[1],*p.bnfsunit(B,S)[0]]]
    def norm_bits(u):
        n=u.norm()
        return sum((int(n.valuation(q))%2)<<i for i,q in enumerate(bad))+((n<0)<<len(bad))
    tests=[[norm_bits(u) for u in units]]
    assert f.subst('x',rational_x).issquare()
    for q,(ideals,vec,scalar) in dat.items():
        ds=sorted(int(h.poldegree()) for h in p.factorpadic(f,q,8)[0])
        assert ds==([6] if q==2 else [2,4])
        assert all(h.poldegree()>1 for h in p.factorpadic(H,q,8)[0])
        # Without a local theta characteristic, one dimension of J/2 dies in the fake map.
        dimension=len(ds)-1+2*int(q==2)-1
        pts=[]
        if q==2:
            pts.append(reduce_mask(vec(p(rational_x)-theta),scalar))
        assert len(span(pts))==dimension
        img=span([*pts,*scalar.values()])
        tests.append([reduce_mask(vec(u),img) for u in units])
    survivors=sum(not any(xor_columns(t,b) for t in tests) for b in range(1<<len(units)))
    assert len(units)==10 and survivors==32
    # S6 has no quadratic subfield in its degree-six point stabilizer field.
    # The 16 rational S-unit classes inject. One fake dimension and the nondivisible
    # difference of the two rational infinities give two independent rational classes mod 2.
    char=p.hyperellcharpoly(f*p.Mod(1,13))
    assert char.polisirreducible()
    print('Rank two. Certified field',K,'S-units',len(units),'survivors',survivors,'Frobenius at 13',char)
    return char


if __name__=='__main__':
    p=Pari();p.default('nbthreads',1);p.allocatemem(128<<20,512<<20,silent=True)
    f,g=[p(str(F).replace('**','^')) for F in canonical_towers()]
    h1=rank_two(p,f,2);h2=rank_two(p,g,0)
    assert h1!=h2

