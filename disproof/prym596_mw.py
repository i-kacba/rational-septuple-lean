"""Paired divisors on y²=g(x), LMFDB 1854.a.11124.1. Run from work with venv/bin/python.

All group operations are exact over a finite field or Q[e]/g(e). The only
7-adic operation is evaluating an already exact coefficient at a Hensel root.
The Mordell-Weil generators over Q are an external LMFDB input.
"""
from math import gcd, lcm
from cypari2 import Pari


class Jacobian:
    def __init__(self, p=None):
        self.par = par = Pari()
        par.allocatemem(64*1024**2, 512*1024**2, silent=True)
        par.default('nbthreads', 1)
        self.p = p
        self.x = x = par('x')
        self.g = par('x^6+2*x^5+3*x^4-6*x^3-7*x^2+4*x+4')
        if p is None:
            z = par('z')
            self.e = e = par.Mod(z, self.g.subst(x, z))
        else:
            assert self.g.poldisc() % p
            self.e = e = par.polrootsmod(self.g, p)[0]
        one = e**0
        self.zero = (par.Pol([one], x), par.Pol([0*one], x))
        self.F = sum(self.g.polcoef(i)*x**(6-i)*(e*x+1)**i for i in range(7))
        assert self.F.poldegree(x) == 5
        x0 = -1/e
        self.G = self.add((x-x0, -2*x0**3), (x, -one))
        self.T = self.add((x-x0, 2*x0**3), (x-x0, 2*x0**3))
        assert self.T != self.zero and self.mul(self.T, 3) == self.zero

    def add(self, A, B):
        u, v = A
        w, z = B
        if u.poldegree() == 0:
            return B
        if w.poldegree() == 0:
            return A
        if u == w and v == -z:
            return self.zero
        s, t, g = self.par.gcdext(u, w)
        if g.poldegree() == 0:
            U = u*w
            V = (v+u*s/g*(z-v)) % U
        else:
            h, k, d = self.par.gcdext(g, v+z)
            U = (u*w).divrem(d*d)[0]
            U = U/U.pollead()
            if U.poldegree() == 0:
                return self.zero
            V = (h*s*u*z+h*t*w*v+k*(v*z+self.F)).divrem(d)[0] % U
        while U.poldegree() > 2:
            h, rem = (self.F-V*V).divrem(U)
            assert rem == 0
            U = h/h.pollead()
            V = (-V) % U
        assert not (self.F-V*V) % U
        return U, V

    def mul(self, A, n):
        if n < 0:
            return self.mul((A[0], -A[1]), -n)
        R = self.zero
        while n:
            if n % 2:
                R = self.add(R, A)
            n //= 2
            if n:
                A = self.add(A, A)
        return R

    def point(self, n, k):
        return self.add(self.mul(self.G, n), self.mul(self.T, k))

    def condition(self, D):
        U, _ = D
        e = self.e
        if U.poldegree() == 2:
            return (e*e+1)*U.polcoef(0)-e*U.polcoef(1)+1
        if U.poldegree() == 1:
            return e-(e*e+1)*U.polcoef(0)
        # Zero corresponds to a rational hyperelliptic fibre at x²=-1.
        assert self.p is not None
        return 0 if self.p % 4 == 1 else 1

    def order(self):
        poly = self.par.hyperellcharpoly(self.g*self.e**0)
        n = int(poly.subst(self.x, 1))
        assert self.mul(self.G, n) == self.zero
        for prime in self.par.factor(n)[0]:
            q = int(prime)
            while n % q == 0 and self.mul(self.G,n//q) == self.zero:
                n //= q
        return n


KNOWN = [(1,-1), (1,0), (1,1), (2,-1), (4,0), (8,0), (12,0)]


def sieve_at(p, modulus, candidates, expected_order):
    J = Jacobian(p)
    order = J.order()
    assert order == expected_order
    step = gcd(order, modulus)
    jump = J.mul(J.G, step)
    left = set()
    for i,k in candidates:
        start = i % step
        D = J.point(start, k)
        for _ in range(start, order, step):
            if J.condition(D) == 0:
                left.add((i,k))
                break
            D = J.add(D, jump)
    print('sieve', p, 'order', order, 'step', step, 'survivors', sorted(left))
    return left


def main():
    par=Pari(); x=par('x')
    base=x**6+4*x**5+14*x**4+24*x**3+21*x**2-4*x+4
    for p,order in ((5,60),(11,163)):
        assert base.poldisc()%p and par.hyperellcharpoly(base*par.Mod(1,p)).subst(x,1)==order
    for p,a,b in ((31,12,26),(43,2,6)):
        assert base.poldisc()%p and base.subst(x,a)%p==base.subst(x,b)%p==0
    J = Jacobian(7)
    assert J.order() == 84 and J.mul(J.G,56) == J.T
    possible = {n for n in range(84) if J.condition(J.mul(J.G,n)) == 0}
    known = {(sign*(n+56*k))%84 for n,k in KNOWN for sign in (-1,1)}
    assert len(known) == 14 and possible-known == {17,67} and known <= possible
    print('paired classes mod 7', sorted(possible))
    bad = {(i,k) for i in range(84) for k in (-1,0,1) if (i+56*k)%84 in {17,67}}
    bad = sieve_at(73, 84, bad, 216)
    assert bad == {(11,1),(73,-1)}
    assert not sieve_at(919, 84, bad, 11984)

    J7 = J
    J = Jacobian()
    par = J.par
    z = par('z')
    # Verify the simple root modulo 7^N using ordinary integers. An element
    # h(e) in Q(e) is evaluated as a rational polynomial at the lifted root.
    N = 80
    e = 2
    deriv = J.g.deriv(J.x)
    for k in range(1,N):
        modulus = 7**(k+1)
        e = (e-int(J.g.subst(J.x,e))*pow(int(deriv.subst(J.x,e)),-1,modulus))%modulus
    assert e%7 == 2 and J.g.subst(J.x,e)%(7**N) == 0

    def residue(v, power):
        a = par.lift(v)
        den = lcm(*(int(c.denominator()) for c in a.Vec()))
        vd = int(par.valuation(den,7))
        assert N >= power+vd
        value = (a*den).subst(z,e)
        assert value.denominator() == 1 and value%(7**vd) == 0
        return int(value//(7**vd))*pow(den//(7**vd),-1,7**power)%(7**power)

    for (n,k), expect_t in zip(KNOWN, (-4,0,0,None,-2,None,par(6)/5)):
        D = J.point(n,k)
        assert J.condition(D) == 0 and D[0].poldegree() == 2
        b,c = D[0].polcoef(1), D[0].polcoef(0)
        t = None if 2*J.e*c==b else -2*c/(2*J.e*c-b)
        assert t == expect_t
        # Non-theta and smooth affine Mumford chart after specialization.
        reduced = J7.point(n,k)
        assert reduced[0].poldegree() == 2
        for f, target in zip(D,reduced):
            for i in range(3):
                assert residue(f.polcoef(i,J.x),1) == int(par.lift(target.polcoef(i,J7.x)))
        vals = [residue(J.condition(J.point(n+28*m,k+m)),3) for m in range(3)]
        if n != 8:
            assert vals[1] % 7 == 0 and vals[1] % 49 != 0
        else:
            assert vals == [0,98,245]  # determines H/49 = m*(a+b*m) modulo 7
        print('exact paired point', (n,k), 't', t, 'H(D+mK) mod 343', vals)

    # For 8G the reduction of H/49 is 5m+4m².
    a = (2*(98//49)-(245//49)*pow(2,-1,7))%7
    b = ((245//49)*pow(2,-1,7)-98//49)%7
    assert {m for m in range(7) if (a*m+b*m*m)%7==0} == {0,4}
    assert a != 0
    bad = {((8+28*4+196*j)%588, (4+j+1)%3-1) for j in range(3)}
    assert not sieve_at(373, 588, bad, 8526)


if __name__ == '__main__':
    main()
