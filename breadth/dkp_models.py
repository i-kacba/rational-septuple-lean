"""Odd-degree monic models of the three single and three double DKP quotients."""
from itertools import combinations
from math import lcm


def models(p):
    u = p('u')
    x = p('x')
    F = 9*u**4+106*u**3+225*u**2-432*u+864
    factors = [3*u,u+6,3*u+16]
    roots = [p(0),p(-6),p(-16)/3]
    for k in (1, 2):
        for I in combinations(range(3), k):
            f = F
            for i in I:
                f *= factors[i]
            if k == 1:
                a = p.pollead(f)
                to_u = x/a+roots[I[0]]
                target = p.subst(f,u,to_u)*a**4
                mark = a*(3-roots[I[0]])
                boundary = -a*roots[I[0]]
            else:
                r0, r1 = [roots[i] for i in I]
                a = p.subst(p.deriv(f),u,r0)
                c = a/(r1-r0)
                # First send r0 to infinity, then translate r1 to zero.
                to_u = r0+a/(x+c)
                target = p.simplify(p.subst(f,u,to_u)*(x+c)**6/a**2)
                mark = a/(3-r0)-c
                boundary = None if r0 == 0 else -a/r0-c
            assert p.poldegree(target)==5 and p.pollead(target)==1
            L = lcm(*(int(z.denominator()) for z in target.Vecrev()))
            target = p.subst(target,x,x/L**2)*L**10
            mark *= L**2
            if boundary is not None:
                boundary *= L**2
            assert p.pollead(target)==1 and p.subst(target,x,0)==0
            # Remove scaling common to the weighted coefficients (x has weight 2).
            C = 1
            for prime in p.factor(abs(p.polcoef(target,4)))[0]:
                exponent = min(int(p.valuation(p.polcoef(target,k),prime))//(2*(5-k))
                               for k in range(1,5))
                C *= int(prime)**exponent
            if C > 1:
                target = p.subst(target,x,C**2*x)/C**10
                mark /= C**2
                if boundary is not None:
                    boundary /= C**2
            yield ''.join(map(str,I)), target, mark, boundary, str(to_u)


if __name__ == '__main__':
    from cypari2 import Pari
    p = Pari()
    x = p('x')
    for name,F,mark,boundary,u in models(p):
        print(name,F,mark,boundary,u)
        print('disc',p.factor(p.poldisc(F)),'red',p.polredabs(F/x))
