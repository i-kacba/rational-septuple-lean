"""Find rational Mumford divisors of degree two on the main DKP curve."""
from math import gcd
from gmpy2 import is_square, isqrt

import dkp_descent as d
from dkp_models import models

p = d.pari
x = d.x
f_coeffs = [2592, -1296, 675, 318, 27]


def quotient_square(A, B, C):
    # Return the two coordinates of Y^2 modulo U, scaled by the square A^4.
    c, l = 0, 1
    R, S = 0, 0
    for i, f in enumerate(f_coeffs):
        m = f*A**(4-i)
        R += m*c
        S += m*l
        c, l = -C*l, A*c-B*l
    norm = A*(A*R*R-B*R*S+C*S*S)
    if norm < 0 or not is_square(norm):
        return None
    trace = 2*A*R-B*S
    w = isqrt(norm)
    for k in (trace+2*w, trace-2*w):
        if k > 0 and is_square(k*A):
            return R, S, int((k-trace)//2), int(isqrt(k*A))
    return None


def square(z):
    q, alpha = z
    return p.issquare(q) and p.nfeltissquare(d.bnf, alpha)


def search(radius, leading):
    model = next(models(p))
    d.install(model)
    T = (p.subst(d.g, x, 0), -d.theta)
    P = (p(81), 81-d.theta)
    span = [(p(1), d.theta**0), T, P, (T[0]*P[0], T[1]*P[1])]
    u = p('u')
    f0 = 3*u*(9*u**4+106*u**3+225*u**2-432*u+864)
    hits = 0
    for A in range(1,leading+1):
        for B in range(-radius,radius+1):
            for C in range(-radius,radius+1):
                if not C or gcd(A,B,C) != 1:
                    continue
                discr = B*B-4*A*C
                if discr >= 0 and is_square(discr):
                    continue
                data = quotient_square(A,B,C)
                if data is None:
                    continue
                R,S,w,t = data
                U = A*u*u+B*u+C
                Y = ((R+p(w)/A)+S*u)/(t*A)
                assert p.Mod(Y**2-f0,U) == 0
                hits += 1
                gx = p.subst(U,u,x/27)*729/A
                z = p.subst(gx,x,0), p.subst(gx,x,d.theta)
                if all(not square((z[0]*w[0],z[1]*w[1])) for w in span):
                    print('SECOND GENERATOR', 'U', U, 'Y', Y, 'delta', z, flush=True)
                    return
    print('degree-two divisor hits',hits,'all in known two-class span',flush=True)


if __name__ == '__main__':
    import sys
    search(*map(int,sys.argv[1:]))
