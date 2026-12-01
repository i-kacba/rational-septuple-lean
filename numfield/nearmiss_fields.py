# Square classes of the failing radicands of the rational near-septuples (nearfam/census.json).
# A 7-set of rationals whose failing radicands all lie in d*Q^2 is a Diophantine septuple over Q(sqrt d).
import json, sys
from fractions import Fraction
import cypari2
pari = cypari2.Pari()
def sqfree(q):
    q = Fraction(q); n = q.numerator*q.denominator
    return int(pari.core(n))
d = json.load(open(sys.argv[1]))
out = []
for e in d:
    xs = [Fraction(x) for x in e['entries']]
    fails = []
    for i in range(7):
        for j in range(i+1, 7):
            r = xs[i]*xs[j]+1
            if r != 0 and not (pari.issquare(r.numerator*r.denominator)):
                fails.append(((i, j), sqfree(r)))
    cls = sorted(set(c for _, c in fails))
    out.append((e['id'], len(fails), cls))
from collections import Counter
print('rows', len(out))
print('by #fails', Counter(n for _, n, _ in out))
one = [o for o in out if len(o[2]) == 1]
print('single square class (septuple over one quadratic field):', len(one))
for o in one:
    if o[1] >= 2: print('  multi-fail same class', o)
print('classes of 20/21 rows:', sorted(Counter(o[2][0] for o in out if o[1] == 1).items(), key=lambda t: abs(t[0]))[:60])
print('19/21 rows:', [o for o in out if o[1] == 2])
