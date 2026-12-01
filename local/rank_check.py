"""Sanity check of Theorem G2: every triple curve of a Diophantine quintuple has rank >= 1
(rank-0 triple curves admit at most one extension). PARI ellrank lower bounds on a sample."""
import random, cypari2
from itertools import combinations
from fractions import Fraction as F
from lsq import known_sextuples
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
random.seed(1)
S = known_sextuples()
sample = random.sample(S, 40)
low0 = 0; tot = 0; tors = {}
for name, X in sample:
    for (a, b, c) in random.sample(list(combinations(X, 3)), 5):
        E = pari.ellinit([0, str(a*b+a*c+b*c), 0, str((a+b+c)*a*b*c), str((a*b*c)**2)])
        E = pari.ellminimalmodel(E)
        r = pari.ellrank(E)
        t = tuple(int(x) for x in pari.elltors(E)[1])
        tors[t] = tors.get(t, 0) + 1
        tot += 1
        if int(r[0]) < 1:
            low0 += 1
            print('rank lower bound 0 for', name, a, b, c, r[:2])
print('triples checked', tot, ' with lower bound 0:', low0, ' torsion:', tors)
