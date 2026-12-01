"""Local admissible region of a 7th element e for a fixed tuple X.

A_p(X) = {e in Q_p^* : 1 + x e in Q_p^2 for all x in X}.
For each valuation w we decide EXACTLY whether some e of valuation w lies in A_p(X):
  True : explicit rational e = p^w * r (r integer) verified with exact Q_p-square tests;
  False: no unit residue r mod p^K (K: 2^5, p^2) passes the NECESSARY pair conditions
         of patterns.pair_possible (sound, see patterns.py).
Every w >= 3 - m (p=2) resp. w >= 1 - m (p odd), m = min v_p(X), is admissible (high zone).
"""
from fractions import Fraction as F
import sys
from collections import Counter
import sympy
from lsq import vp, unit, unit_mod, is_sq_Qp, known_sextuples, almost_septuples
from patterns import pair_possible


def allowed_w(X, p, w):
    VU = [unit(x, p) for x in X]
    Mn = 32 if p == 2 else p * p
    rn = [(v, unit_mod(u, p, 5 if p == 2 else 2)) for v, u in VU]
    nec = [r for r in range(Mn) if r % p and all(pair_possible(p, v + w, rx, r) for v, rx in rn)]
    if not nec:
        return False
    K = 14 if p == 2 else {3: 9, 5: 6, 7: 5}.get(p, 4)
    M = p ** K
    step = Mn
    for r0 in nec:
        for r in range(r0, M, step):
            e = F(p) ** w * r
            if all(is_sq_Qp(x * e + 1, p) for x in X):
                return True
    return None


def admissible_vals(X, p):
    m = min(vp(x, p) for x in X)
    hi = (3 if p == 2 else 1) - m
    lo = -max(vp(x, p) for x in X) - 4
    res = {w: allowed_w(X, p, w) for w in range(lo, hi)}
    return hi, res


def describe(X, p):
    hi, res = admissible_vals(X, p)
    low = sorted(w for w, a in res.items() if a)
    und = sorted(w for w, a in res.items() if a is None)
    return hi, low, und


if __name__ == '__main__':
    S = known_sextuples()
    tot = Counter()
    forced = Counter()
    undet = 0
    rows = []
    for name, X in S:
        row = [name]
        for p in (2, 3, 5, 7):
            hi, low, und = describe(X, p)
            undet += len(und)
            row.append((p, hi, low))
            # forced: v_p(e) >= hi unless e has one of the finitely many low valuations
            forced[(p, 'low-empty' if not low else 'low-nonempty')] += 1
            if not low:
                tot[(p, hi)] += 1
        rows.append(row)
    print('undetermined cases:', undet)
    print('how often the only admissible valuations are the high zone v_p(e) >= hi:')
    for p in (2, 3, 5, 7):
        print(' p=%d' % p, forced[(p, 'low-empty')], 'of', len(S), ' distribution of hi (when forced):',
              sorted((h, c) for (q, h), c in tot.items() if q == p))
    with open('seventh_element_local.txt', 'w') as f:
        f.write('# name ; for p in 2,3,5,7: (p, hi, low) meaning v_p(e) >= hi or v_p(e) in low\n')
        for name, X in S:
            pass
        for row in rows:
            f.write(repr(row) + '\n')
    # joint: sextuples where e is forced into 2^a 3^b | numerator with a+b large
    j = Counter()
    for row in rows:
        a = row[1][1] if not row[1][2] else None
        b = row[2][1] if not row[2][2] else None
        j[(a, b)] += 1
    print('joint forced (min v2(e), min v3(e)) [None = low valuations also possible]:')
    for k, c in sorted(j.items(), key=lambda t: -t[1])[:25]:
        print('  ', k, c)
