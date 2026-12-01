"""Build the finite literature sextuple bank and modular interpolation data."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import scout_formulas as sf

PAIRS = tuple(combinations(range(6), 2))
N = tuple((i, j) for i in range(4) for j in range(i, 4))
D = tuple((i, j) for i in range(3) for j in range(i, 3))
PRIMES = (65521, 65519, 65497, 65479, 65449, 65447, 65437, 65423)


def root(x):
    p, q = isqrt(x.numerator), isqrt(x.denominator)
    assert p*p == x.numerator and q*q == x.denominator
    return F(p, q)


def canonical(xs):
    a = tuple(sorted(xs))
    return min(a, tuple(-x for x in reversed(a)))


def bank():
    rows = {}

    def add(vals, source):
        xs = canonical(F(x) for x in vals)
        assert len(xs) == len(set(xs)) == 6 and all(xs)
        assert sf.check(xs) == [], (source, xs)
        rows.setdefault(xs, set()).add(source)

    for line in (ROOT / 'lit/rathbun_2001_sextuples.txt').read_text().splitlines():
        m = re.match(r'\((\d+)\)\s*\[([^\]]*)\]', line.strip())
        if m:
            add(m[2].split(','), 'Rathbun')
    txt = (ROOT / 'lit/rs/p9.txt').read_text()
    for m in re.finditer(r'\|\s*(\d+)\s*\|\s*\\\{(.*?)\\\}\s*\|', txt):
        xs = []
        for v in re.finditer(r'(-?)\\tfrac\{(\d+)\}\{(\d+)\}|(-?)(\d+)(?=\s*(?:,|$))', m[2]):
            if v[2]:
                xs.append(F(int(v[2]), int(v[3])) * (-1 if v[1] else 1))
            else:
                xs.append(F(int(v[5])) * (-1 if v[4] else 1))
        if len(xs) == 6:
            add(xs, 'Paper 9')
    for name in ('GIBBS_1999', 'MIXED_SIGN_DUJELLA_2009', 'SQUARE_DENOM'):
        for row in getattr(sf, name):
            add(row.split(), name)
    for core, u, v in sf.ALMOST_SEPTUPLES:
        add(core.split() + [u], 'scout almost-septuple')
        add(core.split() + [v], 'scout almost-septuple')
    add('4820/6713 -6713/4820 -12404587884/9588301885 3431235/6471332 283285860/1002165649 -9747036/8089165'.split(),
        'Paper 75 antipodal')
    extra = ROOT / 'nearfam/sources/canonical_bank92.csv'
    if extra.exists():
        import csv
        for row in csv.DictReader(extra.open()):
            xs = list(map(F, row['entries_sorted'].split()))
            bad, = sf.check(xs)
            for i in bad:
                add(xs[:i] + xs[i+1:], 'near-septuple bank')
    return sorted(rows.items())


if __name__ == '__main__':
    rows = bank()
    with open('sextuples.jsonl', 'w') as exact, open('sextuples.mod', 'w') as modular:
        for i, (xs, sources) in enumerate(rows):
            roots = tuple(root(1+xs[u]*xs[v]) for u, v in PAIRS)
            print(json.dumps([list(map(str, xs)), sorted(sources)]), file=exact)
            good = [p for p in PRIMES
                    if all(z.denominator % p for z in xs+roots)
                    and all(not z or z.numerator % p for z in roots)
                    and all((xs[u]-xs[v]).numerator % p for u, v in PAIRS)]
            assert len(good) >= 2, (i, xs)
            print(i, sum(1 << j for j, r in enumerate(roots) if r), file=modular)
            for p in good[:2]:
                vals = [q.numerator*pow(q.denominator, -1, p) % p for q in xs+roots]
                print(p, *vals, file=modular)
    from collections import Counter
    print(len(rows), Counter(t for _, tags in rows for t in tags))
