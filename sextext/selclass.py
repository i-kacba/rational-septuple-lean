"""Decode the 2-Selmer classes of J(C_X) that are not explained by J[2] and D0 into
'sextic coordinates' c = (c_1..c_6) (square classes of the would-be values 1 + x_i e, normalised
mod the diagonal), choosing the representative of smallest support in the coset mod span(J[2], D0).
Usage: selclass.py x1 .. x6
"""
import sys, os
from fractions import Fraction as F
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import descent as D
from descent import pari


def decode(v, gensQ, nS):
    d = []
    for i in range(4):
        val = 1
        for k in range(nS):
            if (v >> (i * nS + k)) & 1:
                val *= gensQ[k]
        d.append(val)
    p = 1
    for x in d:
        p *= x
    d.append(p)
    return [int(pari.core(x)) for x in d]


def sextic(v, info):
    gensQ, nS = info['gensQ'], len(info['gensQ'])
    d = decode(v, gensQ, nS)
    k0 = decode(info['d0'], gensQ, nS)
    m = info['model']
    c = [None] * 6
    for i in range(5):
        c[m.order[i]] = int(pari.core(d[i] * k0[i]))
    c[m.order[5]] = 1
    # normalise mod the diagonal: make the most common class 1
    from collections import Counter
    mc = Counter(c).most_common(1)[0][0]
    return [int(pari.core(x * mc)) for x in c]


def analyse(xs):
    info = D.selmer(xs, want_basis=True)
    ker, known = info['ker'], info['known']
    ks = D.Span()
    for v in known:
        ks.add(v)
    extra = D.Span()
    ex = []
    for v in ker:
        w = ks.reduce(v)
        if w and extra.add(w):
            ex.append(v)
    out = []
    kb = known
    for v in ex:
        best = None
        for bits in product((0, 1), repeat=len(kb)):
            w = v
            for b, kv in zip(bits, kb):
                if b:
                    w ^= kv
            c = sextic(w, info)
            supp = sum(1 for x in c if x != 1)
            if best is None or supp < best[0]:
                best = (supp, c)
        out.append(best)
    return info['bound'], out


if __name__ == '__main__':
    xs = [F(x) for x in sys.argv[1:7]]
    b, out = analyse(xs)
    print('bound', b)
    for supp, c in out:
        print(supp, c)
