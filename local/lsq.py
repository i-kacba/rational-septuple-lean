"""Local (real / p-adic) square tests and data loading for the septuple project.

All arithmetic is exact (Fraction). Nothing here is heuristic.
"""
from fractions import Fraction as F
from itertools import combinations
import re, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def vp(q, p):
    """p-adic valuation of a nonzero rational."""
    q = F(q)
    assert q != 0
    n, d, v = q.numerator, q.denominator, 0
    while n % p == 0:
        n //= p; v += 1
    while d % p == 0:
        d //= p; v -= 1
    return v


def unit(q, p):
    """(v, u) with q = p^v * u, u a p-adic unit given as a rational."""
    v = vp(q, p)
    return v, F(q) / F(p) ** v


def unit_mod(u, p, k):
    """u (rational p-adic unit) reduced mod p^k as an integer in [0, p^k)."""
    m = p ** k
    return (u.numerator * pow(u.denominator, -1, m)) % m


def is_sq_Qp(q, p):
    """q in Q_p^2 (0 counts as a square)."""
    q = F(q)
    if q == 0:
        return True
    v, u = unit(q, p)
    if v % 2:
        return False
    if p == 2:
        return unit_mod(u, 2, 3) == 1
    return pow(unit_mod(u, p, 1), (p - 1) // 2, p) == 1


def sqclass(q, p):
    """Square class of q in Q_p^*/Q_p^*2 as a small tuple."""
    v, u = unit(q, p)
    if p == 2:
        return (v % 2, unit_mod(u, 2, 3))
    return (v % 2, pow(unit_mod(u, p, 1), (p - 1) // 2, p) == 1)


def compat_p(x, y, p):
    return is_sq_Qp(F(x) * F(y) + 1, p)


def compat_R(x, y):
    return F(x) * F(y) + 1 >= 0


def local_clique(xs, p):
    return all(compat_p(x, y, p) for x, y in combinations(xs, 2))


# ---------------------------------------------------------------- data
def load_rathbun():
    out = []
    for line in open(os.path.join(ROOT, 'lit', 'rathbun_2001_sextuples.txt')):
        m = re.match(r'\((\d+)\)\s*\[([^\]]*)\]', line)
        if m:
            out.append((int(m.group(1)), [F(s.strip()) for s in m.group(2).split(',')]))
    return out


def load_skoro4():
    txt = open(os.path.join(ROOT, 'lit', 'skoro4.txt')).read()
    out = []
    for blk in re.findall(r'\{([^{}]*)\}', txt):
        xs = [F(s.strip()) for s in blk.split(',') if s.strip()]
        if len(xs) == 7:
            out.append(xs)
    return out


def known_sextuples():
    """All distinct known sextuples (Rathbun 2001 + scout lists), sorted tuples."""
    sys.path.insert(0, ROOT)
    import scout_formulas as sf
    S = {}
    for i, xs in load_rathbun():
        S.setdefault(tuple(sorted(xs)), 'R%d' % i)
    for name, lst in (('G', sf.GIBBS_1999), ('M', sf.MIXED_SIGN_DUJELLA_2009), ('SD', sf.SQUARE_DENOM)):
        for j, s in enumerate(lst):
            S.setdefault(tuple(sorted(sf.parse(s))), '%s%d' % (name, j))
    for t in (6, 2, F(3, 2), 7, 5, F(5, 2), 11, F(7, 3)):
        try:
            xs = sf.dkms(t)
            if len(set(xs)) == 6 and 0 not in xs and not sf.check(xs):
                S.setdefault(tuple(sorted(xs)), 'DKMS(%s)' % t)
        except ZeroDivisionError:
            pass
    for t in (F(5, 2), 4, 5, 6, F(7, 2)):
        xs = sf.piezas(t)
        if len(set(xs)) == 6 and 0 not in xs and not sf.check(xs):
            S.setdefault(tuple(sorted(xs)), 'PZ(%s)' % t)
    return [(v, list(k)) for k, v in S.items()]


def almost_septuples():
    """Seven-element sets failing exactly one pair (rational), from scout list + Dujella skoro4."""
    sys.path.insert(0, ROOT)
    import scout_formulas as sf
    S = {}
    for q, u, v in sf.ALMOST_SEPTUPLES:
        xs = sf.parse(q) + [F(u), F(v)]
        S.setdefault(tuple(sorted(xs)), 'AS')
    for xs in load_skoro4():
        S.setdefault(tuple(sorted(xs)), 'SK')
    out = []
    for k, v in S.items():
        bad = sf.check(list(k))
        out.append((v, list(k), bad))
    return out
