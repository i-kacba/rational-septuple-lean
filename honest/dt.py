"""Core tools for rational Diophantine tuples (exact arithmetic via gmpy2.mpq)."""
import itertools
import gmpy2
from gmpy2 import mpq, mpz, is_square, isqrt

Q = mpq


def issq(q):
    q = mpq(q)
    return q >= 0 and is_square(q.numerator) and is_square(q.denominator)


def qsqrt(q):
    q = mpq(q)
    return mpq(isqrt(q.numerator), isqrt(q.denominator))


def ok(x, y):
    return issq(x * y + 1)


def count_ok(c, S):
    return sum(1 for s in S if ok(c, s))


def is_tuple(S):
    S = [mpq(s) for s in S]
    return (len(set(S)) == len(S) and all(s != 0 for s in S)
            and all(ok(x, y) for x, y in itertools.combinations(S, 2)))


def missing(S):
    return [(x, y) for x, y in itertools.combinations(S, 2) if not ok(x, y)]


def reg_ext_triple(a, b, c):
    """Regular extensions d = a+b+c+2abc +- 2rst of a Diophantine triple."""
    r, s, t = qsqrt(a * b + 1), qsqrt(a * c + 1), qsqrt(b * c + 1)
    base = a + b + c + 2 * a * b * c
    return [base + 2 * r * s * t, base - 2 * r * s * t]


def reg_ext_quad(a, b, c, d):
    """Dujella's regular extensions of a Diophantine quadruple (abcd != 1)."""
    p = a * b * c * d
    if p == 1:
        return []
    R = 1
    for x, y in itertools.combinations((a, b, c, d), 2):
        R *= qsqrt(x * y + 1)
    s1 = a + b + c + d
    s3 = a * b * c + a * b * d + a * c * d + b * c * d
    den = (p - 1) ** 2
    return [((s1) * (p + 1) + 2 * s3 + 2 * R) / den, ((s1) * (p + 1) + 2 * s3 - 2 * R) / den]


def r4(a, b, c, d):
    return (a + b - c - d) ** 2 - 4 * (a * b + 1) * (c * d + 1)


def r5(a, b, c, d, e):
    # regular quintuple condition with (a,b,c | d,e) split (symmetric polynomial in fact)
    return (a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) ** 2 - 4 * (a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1)


def is_regular_quad(S):
    a, b, c, d = S
    return r4(a, b, c, d) == 0


def is_regular_quint(S):
    a, b, c, d, e = S
    return r5(a, b, c, d, e) == 0


def height(q):
    q = mpq(q)
    return max(abs(q.numerator), q.denominator)


def fmt(S):
    return "{" + ", ".join(str(x) for x in S) + "}"
