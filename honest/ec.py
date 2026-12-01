"""Elliptic curve induced by a Diophantine triple: E': y^2=(x+ab)(x+ac)(x+bc).

Extensions d of {a,b,c} are x(T)/abc for T in P'+2E'(Q), P'=[0,abc].
We enumerate T = sum n_i G_i + tau over a coefficient box and keep those x(T)/abc
that really extend the triple (direct square test, so no descent subtleties).
"""
import itertools
import cypari2
from gmpy2 import mpq
from dt import issq

pari = cypari2.Pari()
pari.allocatemem(1 * 10**9)
pari.default("parisizemax", 2 * 10**9)


def P(q):
    q = mpq(q)
    return pari(f"{q.numerator}/{q.denominator}")


def M(p):
    return mpq(str(p))


def triple_curve(a, b, c):
    A, B, C = P(a), P(b), P(c)
    e1, e2, e3 = A * B, A * C, B * C
    E = pari.ellinit([0, e1 + e2 + e3, 0, e1 * e2 + e1 * e3 + e2 * e3, e1 * e2 * e3])
    return E


def mw_basis(E, effort=1):
    r = pari.ellrank(E, effort)
    gens = list(r[3])
    tors = pari.elltors(E)
    # torsion generators
    tg = list(tors[2])
    tord = list(tors[1])
    tpts = [pari("[0]")]
    for g, o in zip(tg, tord):
        new = []
        for p in tpts:
            q = p
            for k in range(int(o)):
                new.append(q)
                q = pari.elladd(E, q, g)
        tpts = new
    return int(r[0]), int(r[1]), gens, tpts


def box(rank):
    return {0: 0, 1: 14, 2: 7, 3: 4, 4: 3, 5: 2}.get(rank, 1)


def extensions(a, b, c, E=None, N=None, gens=None, tpts=None):
    """Return dict d -> point-description for extensions d of {a,b,c} found in a box."""
    a, b, c = mpq(a), mpq(b), mpq(c)
    if E is None:
        E = triple_curve(a, b, c)
    if gens is None:
        r, R, gens, tpts = mw_basis(E)
    r = len(gens)
    if N is None:
        N = box(r)
    abc = a * b * c
    out = {}
    # multiples of each generator
    mult = []
    for g in gens:
        m = {0: pari("[0]")}
        for k in range(1, N + 1):
            m[k] = pari.ellmul(E, g, k)
            m[-k] = pari.ellneg(E, m[k])
        mult.append(m)
    for coeffs in itertools.product(range(-N, N + 1), repeat=r):
        S = pari("[0]")
        for m, k in zip(mult, coeffs):
            if k:
                S = pari.elladd(E, S, m[k])
        for ti, t in enumerate(tpts):
            T = pari.elladd(E, S, t)
            if len(T) == 1:
                continue
            x = M(T[0])
            d = x / abc
            if d == 0 or d in (a, b, c) or d in out:
                continue
            if issq(a * d + 1) and issq(b * d + 1) and issq(c * d + 1):
                out[d] = (coeffs, ti)
    return out
