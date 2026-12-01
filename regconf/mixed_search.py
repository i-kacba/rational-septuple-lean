"""Bounded search on the same-orbit DKMS–Piezas incidence surface."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scout_formulas import check, regular_fifths


def sqrtq(value):
    if value < 0:
        return None
    n, d = isqrt(value.numerator), isqrt(value.denominator)
    return F(n, d) if n*n == value.numerator and d*d == value.denominator else None


def positive_heights(bound):
    return [F(n,d) for d in range(1,bound+1) for n in range(1,bound+1) if gcd(n,d)==1]


def search(bound):
    points = [z for z in positive_heights(bound) if z != 1]
    parameters = [(k, (k*k-1)/(2*k), (k*k+1)/(2*k)) for k in points if k > 1]
    counts = Counter()
    for r in points:
        ab = r*r-1
        for k, m, w in parameters:
            c = m/ab
            counts['parameter_pairs'] += 1
            for sign in (-1,1):
                add = (m*m+3*ab+2 + sign*2*r**3*w)/(ab*m)
                diff = sqrtq(add*add-4*ab)
                if not diff:
                    continue
                a,b=(add+diff)/2,(add-diff)/2
                if c in (a,b) or check((a,b,c)):
                    continue
                counts['rooted_DKMS_triples'] += 1
                for r0 in (r,-r):
                    d=(2*r0-1)/(c*(r0-1)**2)
                    if not d or d in (a,b,c) or m*d == 1 or check((a,b,c,d)):
                        continue
                    counts['rooted_mixed_boards'] += 1
                    e,f=regular_fifths(a,b,c,d)
                    xs=(a,b,c,d,e,f)
                    print("rooted mixed board", k, r, [str(x) for x in xs], flush=True)
                    if len(set(xs)) == 6 and 0 not in xs and not check(xs):
                        counts['mixed_sextuples'] += 1
                        print(k,r,xs,flush=True)
    print(dict(counts),flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('height',type=int)
    search(parser.parse_args().height)
