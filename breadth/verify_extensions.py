"""Cross-check the lattice enumerator against direct bounded enumeration."""
from math import gcd
import random

from gmpy2 import mpq

import pilot


def main():
    H = 200
    candidates = [mpq(n,d) for d in range(1,H+1) for n in range(-H,H+1)
                  if n and gcd(n,d)==1]
    pool = open('triples500_fixed.txt').read().splitlines()[:100]
    rng = random.Random(20261201)
    checked = 0
    zero = 0
    for line in rng.sample(pool,50):
        xs = tuple(map(mpq,line.split()))
        rank, _, extensions = pilot.extension_points(xs)
        if not rank[3]:
            continue
        direct = {d for d in candidates if d not in xs and all(pilot.isqrtq(d*x+1) for x in xs)}
        assert direct == {d for d in extensions if pilot.height(d)<=H}, xs
        checked += 1
        zero += sum(any(d*x+1==0 for x in xs) for d in direct)
    print('independent exact height-200 cross-check', checked, 'triples, zero-radicand extensions', zero)


if __name__ == '__main__':
    main()
