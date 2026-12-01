"""Cross-check each applicable known sextuple on the pilot's exact row IDs."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
import sys


def key(xs):
    a = tuple(sorted(xs))
    b = tuple(sorted(x[1:] if x.startswith('-') else '-'+x for x in a))
    return min(a,b)


if __name__ == '__main__':
    triples = open('triples500_fixed.txt').read().splitlines()
    known = defaultdict(set)
    for xs,tags in map(json.loads,open('sextuples.jsonl')):
        if max(max(abs(q.numerator),q.denominator) for q in map(F,xs)) > 10**7:
            continue
        for t in combinations(xs,3):
            known[key(t)].add(tuple(xs))

    for path in sys.argv[1:]:
        expected, seen, gaps = set(), set(), set()
        instances = 0
        for r in map(json.loads,open(path)):
            i, _, _, cert, _, _, found, _, _ = r
            lookup = (x.removesuffix('/1') for x in triples[i].split())
            want = known.get(key(lookup))
            if not want:
                continue
            got = set(map(tuple,found))
            miss = want - got
            if miss:
                assert isinstance(cert,str) or not cert[3], (i,triples[i],cert,miss)
                gaps |= miss
            expected |= want
            seen |= want & got
            instances += len(want)
        print(path, 'known expected',len(expected),'known recovered',len(seen),
              'sampled incidences',instances,'missed in at least one base triple',len(gaps),
              'missed entirely',len(expected-seen),flush=True)
