"""Shared exact helpers for sextext/."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations


def is_sq(q):
    return q >= 0 and isqrt(q.numerator) ** 2 == q.numerator and isqrt(q.denominator) ** 2 == q.denominator


def ok6(xs):
    return (len(xs) == 6 and len(set(xs)) == 6 and 0 not in xs
            and all(is_sq(x * y + 1) for x, y in combinations(xs, 2)))


def hgt(x):
    return max(abs(x.numerator), x.denominator)


def canon(xs):
    """Canonical representative of a tuple up to global sign (sorted)."""
    a = tuple(sorted(xs)); b = tuple(sorted(-x for x in xs))
    return min(a, b, key=lambda t: (max(hgt(x) for x in t), [str(x) for x in t]))


def septuple_ok(xs):
    xs = [F(x) for x in xs]
    return (len(xs) == 7 and len(set(xs)) == 7 and 0 not in xs
            and all(is_sq(x * y + 1) for x, y in combinations(xs, 2)))
