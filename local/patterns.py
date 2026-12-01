"""Exact classification of valuation patterns of local Diophantine sets over Q_p.

A *local Diophantine set* over Q_p is a finite X in Q_p^* with 1+xy in Q_p^2 for all
distinct x,y in X.  The *valuation pattern* of X is the sorted multiset of v_p(x).

feasible(p, V):  True  -> an explicit witness (rationals) was found and checked exactly;
                 False -> refuted by an exhaustive search over unit residues mod p^K
                          of NECESSARY conditions (sound because each condition used is
                          implied by 1+xy in Q_p^2, see lemma_conditions).
Unit residues: p=2 -> u mod 32 ; p odd -> u mod p^2.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import functools, random
from lsq import is_sq_Qp

# ------------------------------------------------------------------ necessary conditions
# For a pair with valuation sum s and unit parts with residues r, r' (mod M), return
# False if 1+xy can NOT be a square in Q_p for ANY lift.  Proof of soundness:
#   p odd : s>0 always square.  s<0: 1+xy = xy(1+1/(xy)) and 1+1/(xy) is a 1-unit,
#           so square iff xy square iff s even and r r' a QR mod p.
#           s=0: z=r r' unit.  If z != -1 mod p: 1+z unit, square iff QR mod p.
#                If z = -1 mod p: then 1+z = 0 or v(1+z)>=1; a nonzero square needs
#                even valuation >= 2, so z = -1 mod p^2 is necessary.
#   p = 2 : s>=3 square (1+8Z_2).  s in {1,2}: 1+xy = 3 mod 4 resp. 5 mod 8: never.
#           s<0 odd: odd valuation: never.  s=-2: 4xy = w unit, 1+xy=(w+4)/4,
#           square iff w = 5 mod 8.  s<=-4 even: square iff xy square iff r r' = 1 mod 8.
#           s=0: z = r r' unit; 1+z square in Q_2 iff z=-1 or z = -1 + 4^j w^2-type;
#           mod 32 the values of y^2-1, y in 2Z_2, are {3,15,31}: necessary z mod 32 in that set.
def _qr(a, p):
    return pow(a % p, (p - 1) // 2, p) == 1


def pair_possible(p, s, r1, r2):
    if p == 2:
        if s >= 3:
            return True
        if s in (1, 2) or (s < 0 and s % 2):
            return False
        if s == -2:
            return (r1 * r2) % 8 == 5
        if s <= -4:
            return (r1 * r2) % 8 == 1
        return (r1 * r2) % 32 in (3, 15, 31)
    if s > 0:
        return True
    if s < 0:
        return s % 2 == 0 and _qr(r1 * r2, p)
    z = (r1 * r2) % (p * p)
    if z % p == p - 1:
        return z == p * p - 1
    return _qr(1 + z, p)


def residues(p):
    M = 32 if p == 2 else p * p
    return [r for r in range(M) if r % p]


def necessary_ok(p, V):
    """Exhaustive search over unit residues for a pattern V (sorted list)."""
    R = residues(p)
    n = len(V)
    # quick refutation: a pair whose valuation sum admits no unit product at all
    # (conditions depend only on the product r1*r2, which ranges over all units when r1=1)
    for i in range(n):
        for j in range(i + 1, n):
            if not any(pair_possible(p, V[i] + V[j], 1, r) for r in R):
                return False
    assign = []

    def rec(i):
        if i == n:
            return True
        start = 0
        if i and V[i] == V[i - 1]:
            start = R.index(assign[-1])  # symmetry: same level -> nondecreasing residues
        for r in R[start:]:
            if all(pair_possible(p, V[i] + V[j], assign[j], r) for j in range(i)):
                assign.append(r)
                if rec(i + 1):
                    return True
                assign.pop()
        return False

    return rec(0)


# ------------------------------------------------------------------ witnesses
# SUFFICIENT residue conditions (each implies 1+xy in Q_p^2 for every lift):
#   p=2, s=0: z = r r' mod 128 with z = 3 mod 32 (1+z = 4*(1 mod 8)) or z = 15 mod 128
#             (1+z = 16*(1 mod 8)); s<=-2 and s>=3 cases are exact mod 8 (as above).
#   p odd, s=0: z = r r' mod p^3 with z != -1 mod p and 1+z QR, or z = -1 mod p^2 and
#             (1+z)/p^2 a nonzero QR mod p.
def pair_sufficient(p, s, r1, r2):
    if p == 2:
        if s != 0:
            return pair_possible(2, s, r1 % 32, r2 % 32)
        z = (r1 * r2) % 128
        return z % 32 == 3 or z == 15
    if s != 0:
        return pair_possible(p, s, r1, r2)
    z = (r1 * r2) % p ** 3
    if z % p != p - 1:
        return _qr(1 + z, p)
    if (1 + z) % (p * p):
        return False
    w = ((1 + z) // (p * p)) % p
    return w != 0 and _qr(w, p)


def search(p, V, R, pred):
    n = len(V)
    assign = []
    idx = {r: i for i, r in enumerate(R)}

    def rec(i):
        if i == n:
            return True
        start = idx[assign[-1]] if (i and V[i] == V[i - 1]) else 0
        for r in R[start:]:
            if all(pred(p, V[i] + V[j], assign[j], r) for j in range(i)):
                assign.append(r)
                if rec(i + 1):
                    return True
                assign.pop()
        return False

    return list(assign) if rec(0) else None


def find_witness(p, V):
    M = 128 if p == 2 else p ** 3
    R = [r for r in range(M) if r % p]
    a = search(p, list(V), R, pair_sufficient)
    if a is None:
        return None
    # make distinct rationals (same level & residue -> add multiples of M)
    xs, seen = [], {}
    for v, r in zip(V, a):
        c = seen.get((v, r), 0); seen[(v, r)] = c + 1
        xs.append(F(p) ** v * (r + c * M))
    assert len(set(xs)) == len(xs)
    assert all(is_sq_Qp(x * y + 1, p) for x, y in combinations(xs, 2)), (p, V, xs)
    return xs


@functools.lru_cache(maxsize=None)
def feasible(p, V):
    V = tuple(sorted(V))
    if not necessary_ok(p, list(V)):
        return False
    return True if find_witness(p, V) is not None else None


# ------------------------------------------------------------------ hand-derived rules
def rule2(V):
    """Theorem 2 (2-adic zone rule); returns True/False."""
    V = sorted(V)
    m = V[0]
    if m >= 2:
        return True
    if m == 1:
        return V.count(1) == 1
    if m == 0:
        return V.count(0) <= 2 and all(v >= 3 for v in V if v != 0)
    k = -m
    M = [v for v in V if v <= k]
    H = [v for v in V if v > k]
    if any(v < k + 3 for v in H):
        return False
    if any((v - m) % 2 for v in M):
        return False
    if k == 1:
        return M.count(-1) <= 2 and M.count(1) <= 1
    I = [v for v in M if -k < v <= k - 4]
    J = [v for v in M if v == k - 2]
    T = [v for v in M if v == k]
    # (1) no two elements of I with level-sum in {-2,0,2}
    for a, b in combinations(I, 2):
        if a + b in (-2, 0, 2):
            return False
    # (2) J nonempty => no I-level <= 4-k ; and |J|<=1 if k in (2,3)
    if J:
        if any(v <= 4 - k for v in I):
            return False
        if k in (2, 3) and len(J) > 1:
            return False
    # (3) T nonempty => no element at level 2-k (in I or J)
    if T and any(v == 2 - k for v in I + J):
        return False
    return True


def rule_odd(p, V):
    """Theorem 3 (odd p zone rule): returns True/False."""
    V = sorted(V)
    m = V[0]
    if m > 0:
        return True
    if m == 0:
        return p != 3 or V.count(0) <= 2
    k = -m
    C = [v for v in V if v < k]  # C-zone, includes the minimum level
    if any((v - m) % 2 for v in C):
        return False
    if p == 3:
        # no two C-zone elements with level sum 0
        for a, b in combinations(C, 2):
            if a + b == 0:
                return False
    return True
