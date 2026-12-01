"""Frobenius polynomials of the smooth (3,3) canonical model shared by three rows."""
from itertools import product
from math import gcd
from cypari2 import Pari


def main():
    par = Pari()
    par.default('nbthreads', 1)
    u = par('base')
    v = par.varhigher('fibre', u)
    f = (u*u-4*u)*v**3+(3*u**3+4*u*u-80*u)*v*v+(84*u**3-576*u*u+1024*u-1024)*v
    f += 576*u**3-6016*u*u+20480*u-24576
    orders = []
    for p in (5,7,11,23):
        disc = f.poldisc(v)*par.Mod(1,p)
        assert disc.poldegree(u) == 12 and par.gcd(disc,disc.deriv(u)).poldegree(u) == 0
        assert f.polcoef(3,u).poldisc(v) % p != 0
        counts = []
        for n in range(1,5):
            a = par.ffgen(p**n,'a')
            F = f*a**0
            def fibre_points(poly):
                assert poly != 0
                return len(par.polrootsmod(poly,a))+int(poly.poldegree(v)<3)
            count = fibre_points(F.polcoef(3,u))
            powers = [a**j for j in range(n)]
            for coeff in product(range(p),repeat=n):
                xx = sum(c*b for c,b in zip(coeff,powers))
                count += fibre_points(F.subst(u,xx))
            counts.append(count)
        sums = [p**n+1-N for n,N in enumerate(counts,1)]
        coeff = [1]
        for j in range(1,5):
            vj = -sum(coeff[j-i]*sums[i-1] for i in range(1,j+1))
            assert vj % j == 0
            coeff.append(vj//j)
        L = par.Pol(coeff+[coeff[j]*p**(4-j) for j in range(3,-1,-1)])
        orders.append(int(L.subst('x',1)))
        print(p, counts, L, 'factor degrees', [h.poldegree() for h in par.factor(L)[0]], 'order', orders[-1])
        if p == 5:
            assert counts == [14,26,149,598] and len(par.factor(L)[0]) == 1
        if p == 23:
            assert counts == [24,570,12117,279814] and orders[-1] == 290227
    assert gcd(*orders)==1
    print('torsion order',gcd(*orders))
    x=par('x')
    sextic=(x**6+x**5+2*x**3+2*x**2+1)*par.Mod(1,3)
    special=par.hyperellcharpoly(sextic)
    assert special.subst(x,1)==35
    print('genus-two normalization at 3',special,'order 35')


if __name__ == '__main__':
    main()
