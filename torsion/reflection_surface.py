"""Reflection K3: odd section abscissae, residual genera and square classes."""
from itertools import combinations
from cypari2 import Pari
from sys import argv

p = Pari()
p.allocatemem(260000000,silent=True)
s, z = p('s'), p('z')
E = p.ellinit([0,-1,0,-s*s,s*s])

def even_poly(poly):
    degree = int(p.poldegree(poly,s))
    assert all(not p.polcoef(poly,i,s) for i in range(1,degree+1,2))
    return sum(p.polcoef(poly,2*i,s)*z**i for i in range(degree//2+1))

def abscissa(n):
    u = p.ellmul(E,[0,s],n)[0]
    return even_poly(p.numerator(u))/even_poly(p.denominator(u)) if u else p(0)

def squareclass(q):
    if not q: return q
    poly = p.numerator(q)*p.denominator(q)
    # Yun's square-free decomposition over Q. Retain the leading constant modulo squares.
    lead = p.pollead(poly)
    h = poly/lead
    common = p.gcd(h,p.deriv(h))
    rest = h/common
    out = p(1)
    exponent = 1
    while p.poldegree(rest)>0:
        nxt = p.gcd(rest,common)
        if exponent%2: out *= rest/nxt
        rest,common = nxt,common/nxt
        exponent += 1
    c = p.core(lead*p.denominator(lead)**2)
    return out*c

def residual(u,v):
    return [(z-z*(u+v)+u*v)/(z*(1-z)), (z-u*v)/(z*(1-z))]

def ordinary(q):
    for t in (0,1):
        if not p.subst(q,z,t): q /= z-t
    return q/p.pollead(q)

def branch_table(u,v):
    a,b = map(squareclass,residual(u,v))
    d,e = ordinary(a),ordinary(b)
    union=d*e/p.gcd(d,e)
    return (a,b), tuple(int(p.poldegree(h,z)) for h in (d,e,union))

if __name__=='__main__':
    stop=int(argv[1]) if len(argv)>1 else 13
    U={n:abscissa(n) for n in range(3,stop+1,2)}
    for n,l in combinations(U,2):
        (a,b),(d,e,union)=branch_table(U[n],U[l])
        print(n,l,4*d-1,4*e-1,8*union-3,'d,e,overlap',d,e,d+e-union,flush=True)
        if (n,l)==(3,5): print('A, B primitive representatives over z:',a,b,flush=True)
