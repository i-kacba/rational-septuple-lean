"""Look for a second Jacobian generator via degree-two rational divisors."""
from itertools import product
import sys
import dkp_descent as d
from dkp_models import models

p = d.pari
x = d.x


def square(z):
    q, alpha = z
    return p.issquare(q) and p.nfeltissquare(d.bnf, alpha)


def product_class(a, b):
    return a[0]*b[0], a[1]*b[1]


def rank_lower(model, radius):
    d.install(model)
    T = (p.subst(d.g, x, 0), -d.theta)
    span = [(p(1), d.theta**0)]
    if not square(T):
        span.append(T)
    else:
        print('rational 2-torsion class is divisible by 2', flush=True)

    def add(a, label):
        assert p.issquare(a[0]*p.norm(a[1]))
        imgs = [product_class(a,b) for b in span]
        if all(not square(v) for v in imgs):
            span.extend(imgs)
            print('independent', label, a, flush=True)

    for X in d.marks:
        add((X, X-d.theta), ('point', str(X)))
    if len(span) >= 8:
        return
    if model[0] != '0':
        return
    # In the original coordinates Y^2=3uF(u), y=27^2 Y.
    u = p('u')
    f0 = 3*u*(9*u**4+106*u**3+225*u**2-432*u+864)
    for a,b in product(range(-radius,radius+1),repeat=2):
        for line, branch in ((u*(a*u+b), u), (216+(u-3)*(a*u+b), u-3)):
            residual = (f0-line**2)/branch
            for g in p.factor(residual)[0]:
                deg = int(p.poldegree(g))
                if deg > 2 or not p.subst(g,u,0):
                    continue
                g = g/p.pollead(g)
                # Pull the polynomial back to x=27u. Remainder degree <=2.
                g = p.subst(g,u,x/27)*27**deg
                r = (-1)**deg
                add((r*p.subst(g,x,0),r*p.subst(g,x,d.theta)), ('parabola', str(line), str(g)))
                if len(span) >= 8:
                    print('rank lower bound from classes', len(span).bit_length()-2, flush=True)
                    return
    print('rank lower bound from classes', len(span).bit_length()-2, flush=True)


if __name__ == '__main__':
    for m in models(p):
        if m[0] in sys.argv[1:]:
            rank_lower(m, 100)
