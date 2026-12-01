"""Generate degenerate quintuples {a,-1/a,c(t),c(s),c(1/(Tts))} (CONTEXT fact 2) and test the
local statements D1-D3 of REPORT.md on them (and on paper 1's example)."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import scout_formulas as sf
from lsq import vp, unit_mod, sqclass, is_sq_Qp
from check_regular import regular_subtuples
from patterns import rule2, rule_odd


def G_points(T, N):
    """x with D(1+x^2) square, D=1+T^2: conic through x=T, lines of slope q."""
    D = 1 + T * T
    pts = set()
    # D(1+x^2) = y^2 ; point (T, D). line y = D + q(x-T)
    for num in range(-N, N + 1):
        for den in range(1, N + 1):
            q = F(num, den)
            A = D - q * q
            if A == 0:
                continue
            # D + D x^2 = (D + q(x-T))^2 -> (D - q^2) x^2 - 2q(D - qT) x + (D - (D-qT)^2) = 0, root x=T known
            # sum of roots = 2q(D-qT)/(D-q^2)
            x = 2 * q * (D - q * T) / A - T
            if x != 0:
                pts.add(x)
    return pts


def c_of(T, t):
    return (T * T * t * t - 1) / (T * (1 + t * t))


def inG(T, x):
    return sf.is_sq((1 + T * T) * (1 + x * x))


def quintuples(T, N=12, limit=40):
    a = -1 / T
    Gs = sorted(G_points(T, N), key=lambda x: (abs(x.numerator) + x.denominator))[:400]
    out = []
    for t, s in combinations(Gs, 2):
        if s == 1 / t or t * s * T == 0:
            continue
        if not inG(T, T * t * s):
            continue
        r = 1 / (T * t * s)
        xs = [a, -1 / a, c_of(T, t), c_of(T, s), c_of(T, r)]
        if 0 in xs or len(set(xs)) < 5:
            continue
        if sf.check(xs):
            continue
        out.append(xs)
        if len(out) >= limit:
            break
    return out


def test(xs):
    a, b = xs[0], xs[1]
    cs = xs[2:]
    viol = []
    for p in (3, 7, 11, 19, 23):  # p = 3 mod 4
        if vp(a, p) == 0 and any(vp(c, p) < 0 for c in cs):
            viol.append('D1_%d' % p)
    if vp(a, 3) == 0 and any(vp(c, 3) < 1 for c in cs):
        viol.append('D1_3strong')
    for p in (3, 5, 7, 11, 13):
        k = abs(vp(a, p))
        anchor_low = a if vp(a, p) < 0 else b  # the anchor at level -k
        for c in cs:
            l = vp(c, p)
            if l < k and k > 0:
                if (l - k) % 2 or sqclass(c, p) != sqclass(anchor_low, p):
                    viol.append('D2_%d' % p)
            if l < -k and p % 4 == 3:
                viol.append('D2neg_%d' % p)
    if vp(a, 3) == 0:
        for R in regular_subtuples(xs):
            if a not in R and b not in R:
                viol.append('D3')
    if vp(a, 2) == 0:
        for R in regular_subtuples(xs):
            if not (a in R and b in R):
                viol.append('paper1_thm3')
    if not rule2([vp(x, 2) for x in xs]) or not rule_odd(3, [vp(x, 3) for x in xs]):
        viol.append('zone')
    return viol


if __name__ == '__main__':
    ex = [F(1, 7), F(-7), F(-2457840, 628849), F(-12979872, 4401943), F(-96360, 83167)]
    print('paper-1 example:', test(ex))
    allq = []
    for Tn in range(1, 13):
        for Td in range(1, 8):
            T = F(Tn, Td)
            if T.denominator != Td:
                continue
            for xs in quintuples(T):
                allq.append(xs)
    print('degenerate quintuples generated:', len(allq))
    V = Counter()
    sect = Counter()
    for xs in allq:
        for v in test(xs):
            V[v] += 1
        sect[(vp(xs[0], 2) == 0, vp(xs[0], 3) == 0)] += 1
    print('violations:', dict(V))
    print('sectors (v2(a)=0, v3(a)=0):', dict(sect))
    with open('degenerate_quintuples.txt', 'w') as f:
        for xs in allq:
            f.write(' '.join(str(x) for x in xs) + '\n')
