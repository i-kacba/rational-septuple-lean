"""Check every derived local constraint on all known sextuples and almost septuples,
and collect statistics.  Exact arithmetic throughout."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import sympy
from lsq import vp, unit, unit_mod, is_sq_Qp, sqclass, known_sextuples, almost_septuples
from patterns import rule2, rule_odd

PRIMES = list(sympy.primerange(3, 200))


def support(xs):
    s = set()
    for x in xs:
        for n in (x.numerator, x.denominator):
            s |= set(sympy.factorint(abs(n)).keys())
    return s


def check_tuple(xs):
    """Return list of violated statements (should be empty for any local Diophantine set)."""
    viol = []
    # real place
    if min(xs) < 0 < max(xs) and min(xs) * max(xs) < -1:
        viol.append('R')
    # p = 2 zone rule + unit statements
    V2 = [vp(x, 2) for x in xs]
    if not rule2(V2):
        viol.append('rule2')
    U2 = [x for x in xs if vp(x, 2) == 0]
    if len(U2) > 2:
        viol.append('units2')
    if len(U2) == 2:
        z = unit_mod(U2[0] * U2[1], 2, 7)
        if not (z % 32 == 3 or z % 16 == 15):
            viol.append('units2prod')
    # p = 3
    V3 = [vp(x, 3) for x in xs]
    if not rule_odd(3, V3):
        viol.append('rule3')
    U3 = [x for x in xs if vp(x, 3) == 0]
    if len(U3) > 2:
        viol.append('units3')
    if len(U3) == 2 and unit_mod(U3[0] * U3[1], 3, 2) != 8:
        viol.append('units3prod')
    # odd p: elements with v_p < k (k = max p-power in denominators) share one square class
    for p in support(xs) - {2}:
        V = [vp(x, p) for x in xs]
        if not rule_odd(p, V):
            viol.append('rule_odd%d' % p)
        m = min(V)
        if m < 0:
            cls = {sqclass(x, p) for x, v in zip(xs, V) if v < -m}
            if len(cls) > 1:
                viol.append('class%d' % p)
    # 2-adic square class relations for negative sums
    for x, y in combinations(xs, 2):
        s = vp(x, 2) + vp(y, 2)
        if s <= -4 and sqclass(x, 2) != sqclass(y, 2):
            viol.append('cls2')
        if s == -2 and sqclass(x * 5, 2) != sqclass(y, 2):
            viol.append('cls2_5')
    return viol


def stats_tuple(xs):
    V2 = sorted(vp(x, 2) for x in xs)
    V3 = sorted(vp(x, 3) for x in xs)
    return dict(m2=V2[0], m3=V3[0], u2=V2.count(0), u3=V3.count(0),
                neg=sum(1 for x in xs if x < 0),
                den2=sum(1 for v in V2 if v < 0), den3=sum(1 for v in V3 if v < 0))


if __name__ == '__main__':
    S = known_sextuples()
    print('known sextuples:', len(S))
    allv = Counter()
    st = Counter()
    for name, xs in S:
        v = check_tuple(xs)
        for t in v:
            allv[t] += 1
        s = stats_tuple(xs)
        for k, val in s.items():
            st[(k, val)] += 1
    print('violations on sextuples:', dict(allv))
    for key in ('neg', 'u2', 'u3', 'm2', 'm3', 'den2', 'den3'):
        print(key, sorted((v, c) for (k, v), c in st.items() if k == key))
    A = almost_septuples()
    print('\nalmost septuples:', len(A))
    v6 = Counter()
    v7 = Counter()
    firstbad = Counter()
    for name, xs, bad in A:
        (i, j), = bad
        six = [x for k, x in enumerate(xs) if k not in (i,)]
        six2 = [x for k, x in enumerate(xs) if k not in (j,)]
        for t in check_tuple(six) + check_tuple(six2):
            v6[t] += 1
        for t in check_tuple(xs):
            v7[t] += 1
        w = xs[i] * xs[j] + 1
        ps = [2] + PRIMES
        loc = [p for p in ps if not is_sq_Qp(w, p)]
        firstbad[(w > 0, loc[0] if loc else None)] += 1
    print('violations on 6-subsets:', dict(v6))
    print('violations on the full 7-sets (rules applied as if septuple):', dict(v7))
    print('failing radicand: (positive?, smallest p<200 where it is not a Q_p-square):', sorted(firstbad.items(), key=str))
