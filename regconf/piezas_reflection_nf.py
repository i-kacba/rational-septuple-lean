"""Exact number-field fibres of the two guarded reflected Piezas models."""
import sympy as sy
from cypari2 import Pari

from piezas_reflection_curves import BITS, MATCHES, PAIRS, R5S, make_certificate, r5
from piezas_reflection_elim import cross_eq, p, prod_eq, q, s, sum_eq, T


def numerator(x):
    return sy.cancel(x).as_numer_denom()[0]


def evaluate(expr, vals, pari):
    if expr in vals:
        return vals[expr]
    if expr.is_Rational:
        return pari(str(expr))
    if expr.is_Add:
        return sum(evaluate(a,vals,pari) for a in expr.args)
    if expr.is_Mul:
        v=1
        for a in expr.args:
            v*=evaluate(a,vals,pari)
        return v
    if expr.is_Pow:
        a,i=expr.args
        return evaluate(a,vals,pari)**int(i)
    raise ValueError(expr)


def decode(pari,variant,h0,j0,s0,T0):
    def quadratic(qx, tag):
        var=pari.varhigher(tag)
        return pari.Mod(var,var*var-qx)

    a=quadratic(T0,'qtau')
    db=quadratic(T0*s0*s0-4*h0,'qBD')
    k0=((h0*j0)**2-6*h0*j0-3)/4
    if variant=='I':
        de=quadratic(T0*(1-j0)**2-4*j0,'qEF')
    else:
        de=(2*k0-T0*s0*(1-j0))/db
        assert (de*de-T0*(1-j0)**2+4*j0)==0
    B,D=(a*s0+db)/2,(a*s0-db)/2
    E,F=(a*(1-j0)+de)/2,(a*(1-j0)-de)/2
    A,C=(a-B)/(1+a*B),(a-D)/(1+a*D)
    physical=(a,A,B,C,D,E,F)
    K=quadratic(1+T0,'qStrong')
    spokes=[quadratic(1+a*x,f'qSpoke{i}') for i,x in enumerate((A,C,E))]
    half=a/(1+K)
    assert a==2*half/(1-half*half)
    assert all((ri*ri-1)/a==x for ri,x in zip(spokes,(A,C,E)))
    assert all(x*(1/x)==1 for x in physical)
    for b in R5S:
        assert r5([physical[i] for i in b])==0
    (i,j),(l,m)=MATCHES[variant]
    u,v=physical[i]*physical[j],physical[l]*physical[m]
    assert ((u*v-1)**2-4*(1+u)*(1+v))==0
    for e in PAIRS:
        v1,v2=(physical[i] for i in e)
        # Inversion checks the guard in each field of the finite etale algebra.
        assert (v1-v2)*(1/(v1-v2))==1
        assert (1+v1*v2)*(1/(1+v1*v2))==1
    if variant=='II':
        related=[BITS[0,1]^BITS[0,3], BITS[0,1]^BITS[0,5]]
        make_certificate(physical,None,K,variant,lambda a,b:a/b,lambda a,b:a==b,related)
    make_certificate(physical,spokes,K,variant,lambda a,b:a/b,lambda a,b:a==b)


def field_root(pari,pol,var):
    x=pari('qBase')
    return pari.Mod(x,pari.Pol([pari(str(v)) for v in sy.Poly(pol,var).all_coeffs()],x))


def main():
    pari=Pari()
    TI=sy.solve(sum_eq,T)[0]
    I={p:sy.Rational(8),q:sy.Rational(5,4)}
    t1=sy.cancel(TI.subs(I))
    f1=max((f for f,e in sy.factor_list(numerator(prod_eq.subs(I).subs(T,t1)),s)[1]),
           key=lambda f:sy.degree(f,s))
    d1=field_root(pari,f1,s)
    print('I base',sy.degree(f1,s),f1,flush=True)
    decode(pari,'I',pari(8),pari('5/4'),d1,evaluate(t1,{s:d1},pari))
    print('I ordinary fibre: all 21 individual roots verified',flush=True)

    j0=sy.Integer(2)
    t2=sy.cancel(TI.subs(q,j0))
    c2=numerator(cross_eq.subs(q,j0).subs(T,t2))
    d2=numerator(prod_eq.subs(q,j0).subs(T,t2))
    chain=sy.subresultants(c2,d2,s)
    top=max((f for f,e in sy.factor_list(chain[-1],p)[1]),key=lambda f:sy.degree(f,p))
    p0=field_root(pari,top,p)
    print('II base',sy.degree(top,p),top,flush=True)
    for line in reversed(chain):
        reduced=[sy.rem(co,top,p) for co in sy.Poly(line,s).all_coeffs()]
        normal=sy.Poly.from_list(reduced,s)
        if not normal.is_zero:
            break
    assert normal.degree()==1
    s0=evaluate(-normal.nth(0)/normal.nth(1),{p:p0},pari)
    T0=evaluate(t2,{p:p0,s:s0},pari)
    decode(pari,'II',p0,pari(2),s0,T0)
    print('II ordinary fibre: all 21 individual roots verified',flush=True)


if __name__=='__main__':
    main()
