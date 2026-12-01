"""Odd-degree x-T 2-descent for DKP's last strong-coordinate case."""
from itertools import product
import random

from cypari2 import Pari

pari = Pari()
x = pari('x')
PREC = 48


def install(model):
    global f, g, bnf, theta, S, marks, PREC
    name, f, mark, boundary, _ = model
    g = f/x
    bnf = pari.bnfinit(g, 1)
    theta = pari.Mod(x, g)
    disc = pari.factor(2*pari.poldisc(f))
    S = tuple(map(int, disc[0]))
    PREC = max(48, max(map(int,disc[1]))//2+6)
    marks = [z for z in [mark, boundary] if z and pari.issquare(pari.subst(f,x,z))]
    print('model', name, 'S', S, 'marks', marks, flush=True)


def global_classes():
    assert pari.bnfcertify(bnf) == 1
    primes = [pr for p in S for pr in pari.idealprimedec(bnf, p)]
    sunit = pari.bnfsunit(bnf, primes)
    assert int(sunit[4][0]) & 1, 'nontrivial S-class 2-torsion'
    generators = [theta**0 * z for z in [-1, *bnf.bnf_get_fu(), *sunit[0]]]
    return [(1 << i, pari.norm(z), z) for i,z in enumerate(generators)]


def qpsquare(a, p):
    if a == 0:
        raise ValueError('zero square class')
    v = int(pari.valuation(a, p))
    if v & 1:
        return False
    unit = a / pari(p)**v
    if p == 2:
        return int(pari.lift(pari.Mod(unit, 8))) == 1
    return pari.kronecker(pari.lift(pari.Mod(unit,p)), p) == 1


class Local:
    def __init__(self, p):
        self.p = p
        self.primes = list(pari.idealprimedec(bnf, p))
        self.reps = [(pari(1), theta**0)]
        self.prec = PREC
        self.sources = []
        self.target = len(self.primes) + (2 if p == 2 else 0)

    def equivalent(self, z, w):
        if not qpsquare(z[0]/w[0], self.p):
            return False
        return all(pari.nfislocalpower(bnf, pr, z[1]/w[1], 2)
                   for pr in self.primes)

    def contains(self, a):
        return any(self.equivalent(a, z) for z in self.reps)

    def add(self, a, source):
        if len(self.reps) == 2**self.target:
            return
        assert qpsquare(a[0]*pari.norm(a[1]), self.p), (self.p, source)
        if not self.contains(a):
            self.reps += [(q*a[0], z*a[1]) for q,z in self.reps]
            self.sources.append(source)
            print('local basis', self.p, source, len(self.reps), flush=True)

    def values(self, g0, h0=None):
        d = int(pari.poldegree(g0))
        v0 = pari.subst(g0, x, 0)
        v1 = pari.subst(g0, x, theta)
        w0 = None if h0 is None else pari.subst(h0, x, 0)
        w1 = None if h0 is None else pari.subst(h0, x, theta)
        p = self.p
        if h0 is not None and (not v0 or pari.valuation(v0,p) >= PREC):
            if not w0 or pari.valuation(w0,p) >= PREC-3:
                return None
            v0 = -w0
        elif not v0 or pari.valuation(v0,p) >= PREC-3:
            return None
        # At a root of g, the torsion formula uses -f/g with the common sign.
        # Splice the values in the completions using an idempotent approximated
        # by CRT in the maximal order. For general line divisors v1 is global.
        replace = []
        keep = []
        for pr in self.primes:
            e = int(pr[2])
            v = pari.idealval(bnf, v1, pr) if v1 else PREC*e
            if h0 is not None and v >= PREC*e:
                w = pari.idealval(bnf, w1, pr) if w1 else PREC*e
                if w >= (PREC-3)*e:
                    return None
                replace.append(pr)
            elif v >= (PREC-3)*e:
                return None
            else:
                keep.append(pr)
        if replace and not keep:
            v1 = -w1
        elif replace:
            pr_list = replace+keep
            ideal_factorization = pari.matrix(len(pr_list), 2,
                [pr for pr in pr_list for _ in range(2)])
            for j, pr in enumerate(pr_list):
                ideal_factorization[j,0] = pr
                ideal_factorization[j,1] = PREC*int(pr[2])
            crt = pari.idealchinese(bnf, ideal_factorization,
                                    [-w1]*len(replace)+[v1]*len(keep))
            v1 = pari.nfbasistoalg(bnf, crt)
        return (-1)**d*v0, (-1)**d*v1

    def build(self):
        p = self.p
        branches = list(pari.lift(pari.factorpadic(f,p,PREC)[0]))
        assert len(branches) == len(self.primes)+1
        for i, g0 in enumerate(branches):
            h0 = pari(1)
            for j, g1 in enumerate(branches):
                if i != j:
                    h0 *= g1
            a = self.values(g0,h0)
            if a is not None:
                self.add(a, ('torsion', i))
        for mark in marks:
            self.add((mark, mark-theta), ('point', str(mark)))
        rng = random.Random(p)
        for k in range(700):
            if len(self.reps) == 2**self.target:
                break
            a = rng.randrange(2*p+5)
            b = rng.randrange(1,4*p+5)
            c = 0 if k < 150 else rng.randrange(p+5)
            v = c*x*x+a*x+b
            fv = f-v**2
            factors = pari.factorpadic(fv,p,PREC)
            for factor, exponent in zip(*factors):
                if exponent != 1 or pari.pollead(factor) != 1:
                    continue
                z = self.values(pari.lift(factor))
                if z is not None:
                    self.add(z, ('section', c, a, b, str(pari.lift(factor))))
        assert len(self.reps) <= 2**self.target
        return len(self.reps) == 2**self.target


def combine(a,b):
    return a[0]^b[0], a[1]*b[1], a[2]*b[2]


def restrict(basis, local):
    span = [(0, pari(1), theta**0)]
    kernel = []
    for g0 in basis:
        imgs = [combine(g0, v) for v in span]
        for img in imgs:
            if local.contains(img[1:]):
                kernel.append(img)
                break
        else:
            span += imgs
    return kernel


def run(model):
    install(model)
    gens = global_classes()
    print('global classes', 2**len(gens), flush=True)
    for p in S:
        local = Local(p)
        if not local.build():
            print('skip incomplete local image', p, 'size', len(local.reps), 'target', 2**local.target, flush=True)
            continue
        gens = restrict(gens, local)
        print('remaining', p, 2**len(gens), [m for m,q,z in gens], flush=True)
    print('rank upper bound', len(gens)-1, flush=True)
    return gens


if __name__ == '__main__':
    import sys
    from dkp_models import models
    for model in models(pari):
        if model[0] in sys.argv[1:]:
            run(model)
