"""Replay modular Paper 122 survivors over Q, and audit sample rejections."""
from fractions import Fraction as F
import json
from pathlib import Path
import random
import sys

from corpus import N, D, PAIRS, root
import scout_formulas as sf


def kernel(xs, roots):
    def entry(a,b,i,j):
        return a**i*b**j + (a**j*b**i if i != j else 0)

    M = [[entry(xs[i],xs[j],a,b) for a,b in N]
         + [-r*entry(xs[i],xs[j],a,b) for a,b in D]
         for (i,j),r in zip(PAIRS,roots)]
    pivots = []
    for c in range(16):
        k = len(pivots)
        for i in range(k,15):
            if M[i][c]:
                M[i],M[k] = M[k],M[i]
                break
        else:
            continue
        pivots.append(c)
        u = M[k][c]
        M[k] = [v/u for v in M[k]]
        for i in range(k+1,15):
            if M[i][c]:
                u = M[i][c]
                M[i] = [a-u*b for a,b in zip(M[i],M[k])]
    if len(pivots) != 15:
        return len(pivots), None
    free, = set(range(16))-set(pivots)
    coeff = [F(0)]*16
    coeff[free] = F(1)
    for row,c in reversed(list(zip(M,pivots))):
        coeff[c] = -sum(a*b for a,b in zip(row[c+1:],coeff[c+1:]))
    for (i,j), r in zip(PAIRS,roots):
        assert (sum(c*entry(xs[i],xs[j],a,b) for c,(a,b) in zip(coeff[:10],N))
                == r*sum(c*entry(xs[i],xs[j],a,b) for c,(a,b) in zip(coeff[10:],D)))
    return 15, coeff


def decode(xs, mask):
    roots = [(-1)**bool(mask >> i & 1)*root(1+xs[u]*xs[v]) for i,(u,v) in enumerate(PAIRS)]
    rank, coeff = kernel(xs,roots)
    if rank != 15:
        return 'rank_jump', rank
    def at(ids,x):
        return sum(coeff[i]*x**j for j,i in enumerate(ids))
    uv = []
    for x in xs:
        p = at((3,6,8,9),x)
        n = at((2,5,7,8),x)
        d = at((12,14,15),x)
        uv.append((2*p*n + (sum(xs)-x)*p*p - x*d*d,p*p))
    for u,v in uv:
        if v:
            e = -u/v
            break
    else:
        return 'zero_V', None
    if any(u+e*v for u,v in uv):
        return 'rejected', None
    if not e or e in xs:
        return 'boundary', str(e)
    if sf.check([*xs,e]):
        return 'spoke_failed', str(e)
    return 'SEPTUPLE', list(map(str,[*xs,e]))


if __name__ == '__main__':
    rows = [tuple(map(F,xs)) for xs,_ in map(json.loads,open('sextuples.jsonl'))]
    for path in sys.argv[1:]:
        for line in Path(path).read_text().splitlines():
            i, mask, _ = map(int,line.split())
            print(i,mask,*decode(rows[i],mask))
    rng = random.Random(122)
    for i in rng.sample(range(len(rows)),20):
        status, _ = decode(rows[i],rng.randrange(2**15)&~1)
        assert status == 'rejected', (i,status)
    print('20 random modular rejections also rejected over Q')
