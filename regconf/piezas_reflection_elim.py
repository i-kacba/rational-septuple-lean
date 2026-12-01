"""Exact Vieta quotient models for the reflected Piezas equations."""
import sympy as z

p,q,s,T,w,u=z.symbols('p q s T w u')
m=p*q
L=(1-m)**2
G=1+T*(s+p)
A=2*(s*(1+2*q+m)+(1-q)*(1+2*p+m))
M=(s+q-1)**2
sum_eq=(2*(1-p)+(T-1)*s)*L-A*G
prod_eq=(1+T)*(1+p)*L-G*(T*M+L-4*(1+p)*(1+q))
k=(m*m-6*m-3)/4
cross_eq=k*(T*s*(1-q)-k)-T*(p*(1-q)**2+q*s*s)+4*m
first={p:(2*w-1)/(w-1)**2,q:w*w-1}
n=z.expand(sum_eq).coeff(T,0)
d=z.expand(sum_eq).coeff(T,1)


def numerator(x):
    return z.cancel(x).as_numer_denom()[0]


def first_quotient():
    t1=z.cancel((-n/d).subs(first,simultaneous=True))
    raw=numerator(prod_eq.subs(first,simultaneous=True).subs(T,t1))
    fs=z.factor_list(raw,w,s)[1]
    main=next(f for f,e in fs if z.degree(f,s)==4)
    if z.Poly(z.Poly(main,s).LC(),w).LC()<0:
        main=-main
    return main,t1,fs


def second_quotient():
    t2=-n/d
    prod_raw=numerator(prod_eq.subs(T,t2))
    cross_raw=numerator(cross_eq.subs(T,t2))
    prod_core=next(f for f,e in z.factor_list(prod_raw,p,q,s)[1] if z.degree(f,s)==4)
    chain=z.subresultants(prod_core,cross_raw,s)
    fs=z.factor_list(chain[-1],p,q)[1]
    main=max((f for f,e in fs),key=lambda f:z.total_degree(f))
    return main,t2,fs,chain


def check_exceptional():
    nf=numerator(n.subs(first,simultaneous=True)); df=numerator(d.subs(first,simultaneous=True))
    exc=z.factor(z.resultant(nf,df,s))
    assert set(z.factor_list(exc,w)[1]) == {(w,15),(w-2,1),(w-1,3),(w+1,1)}
    assert z.Poly(z.gcd(nf.subs(w,2),df.subs(w,2)),s).monic().as_expr() == s+2
    assert z.expand(prod_eq.subs({p:3,q:3,s:-2})-256*(T+1)) == 0
    H,ti,fs,chain=second_quotient()
    assert min(z.degree(H,p),z.degree(H,q))==16
    assert H.subs({p:3,q:3})==0 and z.diff(H,p).subs({p:3,q:3})!=0
    linear=z.Poly(chain[-2],s)
    assert linear.degree()==1 and not z.Poly(linear.LC(),p,q).rem(z.Poly(H,p,q)).is_zero
    main_factors=[f for f,e in fs if f!=H]
    print('II resultant companion factors:',main_factors)
    ep=z.factor(z.resultant(n,d,s).subs(p,u/q))
    print('II exceptional projection:',ep)
    for rel in ({p:-1/(q+2),s:2/(q+2)}, {p:(2*q+3)/q,s:(-q-3)/q}):
        assert not numerator(n.subs(rel,simultaneous=True))
        assert not numerator(d.subs(rel,simultaneous=True))
        g=z.resultant(*(numerator(E.subs(rel,simultaneous=True)) for E in [prod_eq,cross_eq]),T)
        assert g!=0
        print('Exceptional finite eliminant:',z.factor(g))
    core=next(f for f,e in z.factor_list(numerator(prod_eq.subs(T,ti)),p,q,s)[1]
              if z.degree(f,s)==4)
    cross=numerator(cross_eq.subs(T,ti))
    low=(
        ({q:1},s),
        ({p:-1/(q+2)},s-2/(q+2)),
        ({p:(2*q+3)/q},s+(q+3)/q),
        ({q:-(u*u+3)/4,p:-4*u/(u*u+3)},z.Integer(1)),
    )
    for rel,expected in low:
        main,candidate=(numerator(eq.subs(rel,simultaneous=True)) for eq in (core,cross))
        # Use a common coefficient field if a specialization makes one equation constant.
        field=z.QQ.frac_field(*((main.free_symbols|candidate.free_symbols)-{s}))
        g=z.Poly(main,s,domain=field).gcd(z.Poly(candidate,s,domain=field)).monic()
        assert z.cancel(g.as_expr()-expected)==0
    assert d.subs({s:0,q:1})==0
    assert z.cancel(n.subs({s:0,q:1})+2*(p-1)**3)==0
    # An entire s-line at fixed (p,q) would require both coefficients of n in s to vanish.
    for pp,qq in [(1,-3),(-1,-3)]:
        print('Exceptional (p,q)',pp,qq,'n,d:',*(z.factor(f.subs({p:pp,q:qq})) for f in [n,d]))
    for rel in ({p:3,q:3,s:-2},{p:-5,q:-z.Rational(9,5),s:10}):
        assert numerator(prod_eq.subs(rel,simultaneous=True))!=0
    print('II degree',z.total_degree(H),'bidegree',(z.degree(H,p),z.degree(H,q)))


if __name__=='__main__':
    proj,t1,fs=first_quotient()
    print('I factors by s-degree:',[(z.degree(f,s),z.degree(f,w),e) for f,e in fs])
    print('I check regular body:', z.factor(proj.subs(w,2)))
    check_exceptional()
