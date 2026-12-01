"""Elliptic quotients of the midpoint matching curve for a fixed square-mean triangle."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
from collections import Counter
import argparse


def mean_root(a, b):
    n = (a*a+b*b)//2
    z = isqrt(n)
    assert 2*z*z == a*a+b*b
    return z


def elliptic_models(a, b, c):
    """Yield monic cubics y²=x³+B*x²+C*x+D and the point from length d=b."""
    shifts = [0, 4*a*a*b*c, (a*a+b*c)**2, a*a*(b+c)**2]
    x0 = a*a*(b-c)**2
    roots = [a*abs(b-c), a*(b+c), 2*mean_root(a,b)*mean_root(a,c), 2*a*mean_root(b,c)]
    assert len(set(shifts)) == 4 and [r*r for r in roots] == [x0+h for h in shifts]
    for omit in range(4):
        h,j,k = [s for i,s in enumerate(shifts) if i != omit]
        coeff = (h+j+k, h*j+j*k+k*h, h*j*k)
        yield str(omit), coeff, (F(x0), F(prod(r for i,r in enumerate(roots) if i != omit)))
    h,j,k = shifts[1:]
    lead = h*j*k
    coeff = (h*j+j*k+k*h, lead*(h+j+k), lead**2)
    yield "quartic", coeff, (F(lead,x0), F(lead*prod(roots),x0*x0))


def sqrtq(x):
    u, v = isqrt(x.numerator), isqrt(x.denominator)
    assert u*u*x.denominator == v*v*x.numerator
    return F(u,v)


def monic(lead, shifts):
    h,j,k = shifts
    u,v,w = lead*h, lead*j, lead*k
    return u+v+w, u*v+v*w+w*u, u*v*w


def jacobian_models(a, b, c):
    """The 17 factors, scaled integrally so d=b provides a marked point on every cubic."""
    # Multiply all four lengths and d by a: the fourth length BC/A becomes integral.
    A,B,C,H = a*a, a*b, a*c, b*c
    lens = [A,B,C,H]
    d0 = B
    x = F(d0*d0)
    sqs = [h*h for h in lens]
    for ij in combinations(range(4),2):
        e,f = (sqs[i] for i in ij)
        coeff = monic(1,(0,e,f))
        yield ("2",ij), coeff, (x, sqrtq(x*(x+e)*(x+f)))
    for ijk in combinations(range(4),3):
        e,f,g = (sqs[i] for i in ijk)
        coeff = monic(2,(e,f,g))
        P = (2*x, 2*sqrtq(2*(x+e)*(x+f)*(x+g)))
        yield ("3+",ijk), coeff, P
        # y²=2(1+e*z)(1+f*z)(1+g*z), z=1/d², followed by X=2efg*z.
        shift = (2*f*g, 2*e*g, 2*e*f)
        coeff = monic(1,shift)
        X = 2*e*f*g/x
        yield ("3-",ijk), coeff, (X,sqrtq(prod(X+h for h in shift)))
    # The even quotient of the genus-three factor has a quartic with root -A².
    # Put z=1/(x+A²). Its cubic has factors 1+(s_i-A²)*z.
    e,f,g = (h-A*A for h in sqs[1:])
    shift = (f*g,e*g,e*f)
    X = e*f*g/(x+A*A)
    yield ("4 even",()), monic(1,shift), (X,sqrtq(prod(X+h for h in shift)))
    # The other two degree-two quotients, then the standard isogeny for an even quartic.
    L = B*C
    for sign in (1,-1):
        u = d0+F(sign*L,d0)
        e,f = (A-sign*H)**2,(B-sign*C)**2
        X = u*u
        yield ("4 inv",sign), monic(1,(0,e,f)), (X,sqrtq(X*(X+e)*(X+f)))


def add(p, q, b, c, prime):
    if p is None:
        return q
    if q is None:
        return p
    x,y = p
    u,v = q
    if x == u:
        if (y+v) % prime == 0:
            return None
        slope = (3*x*x+2*b*x+c)*pow(2*y,-1,prime) % prime
    else:
        slope = (v-y)*pow(u-x,-1,prime) % prime
    t = (slope*slope-b-x-u) % prime
    return t, (slope*(x-t)-y) % prime


def certifies_infinite(coeff, point):
    b,c,d = coeff
    x,y = point
    assert y*y == x**3+b*x*x+c*x+d
    discriminant = b*b*c*c-4*c**3-4*b**3*d-27*d*d+18*b*c*d
    for p in (1009,1013,1019,1021,1031,1033,1039,1049,1051,1061):
        if discriminant % p == 0 or x.denominator % p == 0:
            continue
        red = lambda u: u.numerator*pow(u.denominator,-1,p) % p
        p1 = (red(x),red(y))
        p2 = add(p1,p1,b,c,p)
        p4 = add(p2,p2,b,c,p)
        if add(p2,p4,b,c,p) is not None and add(p4,p4,b,c,p) is not None:
            # Full rational two-torsion forces every rational torsion order to divide 6 or 8.
            return True
    return False


def scan():
    lines = Path(__file__).with_name("means_23m.txt").read_text().splitlines()
    ntri = nmodels = nfactors = 0
    pending, jp = [], []
    for line in lines:
        if not line.startswith("T "):
            continue
        lengths = list(map(int,line.split()[1:]))
        ntri += 1
        for i,a in enumerate(lengths):
            b,c = [v for j,v in enumerate(lengths) if j != i]
            for name, coeff, point in elliptic_models(a,b,c):
                nmodels += 1
                if not certifies_infinite(coeff, point):
                    pending.append((a,b,c,name))
            for name, coeff, point in jacobian_models(a,b,c):
                nfactors += 1
                if not certifies_infinite(coeff, point):
                    jp.append((a,b,c,name))
    print("triangles", ntri, "elliptic quotients with multiplicity", nmodels,
          "possible torsion on the marked point", len(pending))
    for item in pending[:12]:
        print("pending", *item)
    print("genus-17 Jacobian factors with multiplicity", nfactors,
          "possible torsion on first marked point", len(jp))
    for item in jp[:12]:
        print("Jacobian pending", *item)
    return pending,jp


def example_ranks():
    from cypari2 import Pari
    pari = Pari()
    pari.allocatemem(160000000,silent=True)
    intervals, traces = [], []
    primes = (137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239)
    for _,(b,c,d),point in jacobian_models(89,191,329):
        model = pari.ellinit([0,b,0,c,d])
        known = pari([pari(str(q)) for q in point])
        r = pari.ellrank(model,1,pari([known]))
        intervals.append((int(r[0]),int(r[1])))
        traces.append(tuple(int(pari.ellap(model,p)) for p in primes))
    print("genus-17 Jacobian rank bounds for A=89, B=191, C=329", tuple(map(sum,zip(*intervals))))
    print("Neron-Severi rank upper bound over Q",sum(n*(n+1)//2 for n in Counter(traces).values()))


def magic_residues():
    prime, m, p, q = 73, 1, 5, 2
    squares = {v*v % prime for v in range(1,prime)}
    grid = [(m+i*p+j*q)%prime for i,j in
            [(1,0),(-1,-1),(0,1),(-1,1),(0,0),(1,-1),(0,-1),(1,1),(-1,0)]]
    matches = [(m*m+i*p*p+j*q*q)%prime for i,j in ((-1,-1),(1,-1),(-1,1))]
    assert len(set(grid)) == 9 and set(grid) <= squares
    assert all(s and s not in squares for s in matches)
    print("magic square modulo 73", grid, "matching residues", matches)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--example-ranks",action="store_true")
    args = parser.parse_args()
    scan()
    magic_residues()
    if args.example_ranks:
        example_ranks()
