"""Verify the valuation-of-regular-extension theorems on all known sextuples.

Lemma E: if x_1..x_{j-1} (j=3,4,5) all lie in 4Z_2, every regular j-th element has v_2 = 1;
         if they all lie in pZ_p (p odd), every regular j-th element is = +-2 mod p.
Theorem R2/R3 (consequences): see REPORT.md.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from lsq import vp, unit_mod, known_sextuples
import random


def R3(a, b, c):
    return a * a + b * b + c * c - 2 * a * b - 2 * a * c - 2 * b * c - 4


def R4(a, b, c, d):
    return (a + b - c - d) ** 2 - 4 * (a * b + 1) * (c * d + 1)


def R5(a, b, c, d, e):
    return (a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) ** 2 - 4 * (a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1)


def regular_subtuples(X):
    out = []
    for j, R in ((3, R3), (4, R4), (5, R5)):
        for S in combinations(X, j):
            if R(*S) == 0:
                out.append(S)
    return out


def predicted_ok_2(X, S):
    """Lemma E at p=2: if >= j-1 members of S lie in 4Z_2, then the remaining member
    (for every choice) must have v_2 = 1."""
    j = len(S)
    big = [x for x in S if vp(x, 2) >= 2]
    if len(big) == j:
        return False
    if len(big) == j - 1:
        (other,) = [x for x in S if vp(x, 2) < 2]
        return vp(other, 2) == 1
    return True


def predicted_ok_p(X, S, p):
    j = len(S)
    big = [x for x in S if vp(x, p) >= 1]
    if len(big) == j:
        return False
    if len(big) == j - 1:
        (other,) = [x for x in S if vp(x, p) < 1]
        return vp(other, p) == 0 and unit_mod(other, p, 1) in (2 % p, (-2) % p)
    return True


if __name__ == '__main__':
    # 1. random test of Lemma E with exact regular extensions built from random parents
    import sys, os
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    import scout_formulas as sf
    S = known_sextuples()
    viol = Counter()
    sectors = Counter()
    nreg = Counter()
    for name, X in S:
        regs = regular_subtuples(X)
        V2 = sorted(vp(x, 2) for x in X)
        m2 = V2[0]
        U2 = V2.count(0)
        V3 = sorted(vp(x, 3) for x in X)
        sec = ('m2=%d' % m2 if m2 >= 0 else 'm2<0', 'u2=%d' % U2 if m2 == 0 else '')
        sectors[sec] += 1
        nreg[(sec, len(regs) > 0)] += 1
        for R in regs:
            if not predicted_ok_2(X, R):
                viol['E2'] += 1
            for p in (3, 5, 7, 11, 13):
                if not predicted_ok_p(X, R, p):
                    viol['E%d' % p] += 1
            # Theorem R2 statements
            if m2 >= 2:
                viol['R2a'] += 1
            if m2 == 1 and not any(vp(x, 2) == 1 for x in R):
                viol['R2b'] += 1
            if m2 == 0:
                units = [x for x in X if vp(x, 2) == 0]
                if not all(u in R for u in units) and len(units) == 2:
                    viol['R2c2'] += 1
                if len(units) == 1:
                    viol['R2c1'] += 1
            if V3[0] >= 0 and not any(vp(x, 3) == 0 for x in R):
                viol['R3'] += 1
    print('sextuples:', len(S))
    print('violations:', dict(viol))
    print('sectors (2-adic):', dict(sectors))
    print('has a regular 3/4/5-subtuple, by sector:', dict(nreg))
