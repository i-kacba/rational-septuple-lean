"""Exact reference for RegularSeven / SignedSeven (refl/ReflectionStatements.lean).

u = p/q, v = r/s half-angle tangents:  a = (1-u^2)/(1+u^2), alpha = 2u/(1+u^2)  (same for b, beta).
RegularSeven: 1+ab, 1-ab, 1-d^2, 1-cd squares, c = (a+b)/(1+ab), d = 2 alpha beta/(1-a^2 b^2)
  => signedOut a b (-d) P  (P = alpha*beta*e', e'^2 = 1-d^2) is a septuple, given the guards.
SignedSeven: Signed3 a b c (Raw [a,b,c] and 1+ab,1+ac,1+bc squares), P^2=(1-a^2)(1-b^2)(1-c^2),
  guards  =>  (septuple <=> J = 1+ab+ac+bc square).
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


def is_sq(x):
    x = F(x)
    return x >= 0 and isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def sqrtq(x):
    x = F(x)
    return F(isqrt(x.numerator), isqrt(x.denominator))


def cosin(u):
    u = F(u)
    return (1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)


# ---- Lean definitions, transcribed ----
def J(a, b, c): return 1 + a * b + a * c + b * c
def N(a, b, c): return a + b + c + a * b * c
def coord(s, k, x): return (s + x) / k
def mate(h, x): return (h - x) / (1 + h * x)


def entries(s, k, L):
    xs = [coord(s, k, x) for x in L]
    return [s / k] + xs + [mate(s / k, x) for x in xs]


def chart(s, k, L):
    return k != 0 and all(1 + (s / k) * coord(s, k, x) != 0 for x in L)


def signedOut(a, b, c, P):
    j = J(a, b, c)
    return entries(N(a, b, c) / j, P / j, [-a, -b, -c])


def signedChart(a, b, c, P):
    j = J(a, b, c)
    return j != 0 and P != 0 and chart(N(a, b, c) / j, P / j, [-a, -b, -c])


def ordinary(L):
    return len(set(L)) == len(L) and all(x != 0 for x in L)


def is_septuple(L):
    return len(set(L)) == 7 and all(x != 0 for x in L) and all(is_sq(x * y + 1) for x, y in combinations(L, 2))


def regular_quantities(a, b, al, be):
    c = (a + b) / (1 + a * b)
    d = 2 * al * be / (1 - (a * b) ** 2)
    return dict(c=c, d=d, q1=1 + a * b, q2=1 - a * b, q3=1 - d * d, q4=1 - c * d)


def regular_seven_check(a, b, al, be):
    """returns list of (e', tuple, guards_ok, is_septuple) for both e' when 1-d^2 is square"""
    Q = regular_quantities(a, b, al, be)
    out = []
    if not is_sq(Q['q3']):
        return Q, out
    e = sqrtq(Q['q3'])
    d = Q['d']
    for ep in (e, -e):
        P = al * be * ep
        try:
            guards = signedChart(a, b, -d, P) and (1 - b * d != 0)
            T = signedOut(a, b, -d, P) if J(a, b, -d) != 0 and P != 0 else None
        except ZeroDivisionError:
            guards, T = False, None
        ok = guards and T is not None and ordinary(T)
        out.append((ep, T, ok, T is not None and is_septuple(T)))
    return Q, out


def signed_seven_check(a, b, c):
    """Signed3 + J square -> septuple (given guards). returns list over P = +-sqrt(...)"""
    res = []
    P2 = (1 - a * a) * (1 - b * b) * (1 - c * c)
    if not is_sq(P2):
        return res
    P0 = sqrtq(P2)
    for P in (P0, -P0):
        try:
            g = signedChart(a, b, c, P) and 1 + b * c != 0
            T = signedOut(a, b, c, P)
        except ZeroDivisionError:
            res.append((P, None, False, False)); continue
        res.append((P, T, g and ordinary(T), is_septuple(T)))
    return res


# ---- homogeneous integer forms used by the sieve (u=p/q, v=r/s) ----
def forms(p, q, r, s):
    A = p * p + q * q; B = r * r + s * s
    X = p * p * r * r + q * q * s * s; Y = p * p * s * s + q * q * r * r
    W = 2 * p * q * r * s
    F1 = 2 * A * B * X                     # 1+ab
    F2 = 2 * A * B * Y                     # 1-ab
    F3 = (X * Y) ** 2 - (W * A * B) ** 2   # 1-d^2   (X*Y -+ W*A*B)
    T = X * X * Y - W * (q * q * s * s - p * p * r * r) * A * B
    F4 = Y * T                             # 1-cd
    return F1, F2, F3, F4


if __name__ == '__main__':
    import random
    random.seed(5)
    for _ in range(300):
        p, q, r, s = (random.randint(1, 60) for _ in range(4))
        u, v = F(p, q), F(r, s)
        a, al = cosin(u); b, be = cosin(v)
        if a * b in (1, -1) or a == b:
            continue
        Q = regular_quantities(a, b, al, be)
        Fs = forms(p, q, r, s)
        for key, Fv in zip(('q1', 'q2', 'q3', 'q4'), Fs):
            x = Q[key]
            # same square class: x * Fv must be a rational square (or both zero)
            if x == 0 or Fv == 0:
                assert x == 0 and Fv == 0, (key, p, q, r, s)
            else:
                assert is_sq(x * Fv), (key, p, q, r, s, x, Fv)
        assert Q['c'] == (1 - u * u * v * v) / (1 + u * u * v * v)
    print('forms agree with the rational quantities (300 random pairs)')
