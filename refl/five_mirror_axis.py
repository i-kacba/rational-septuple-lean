"""Exhaust primitive strong axes of height at most a million on each retained component."""
import json
import subprocess
import sys
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

import numpy as np
from flint import fmpq_mpoly_ctx
from sympy import primerange

from five_mirror_height import REG, axis_model, coeffs, plane_factors, ratroots, root
from four_height import powers
from mirror_models import Models


def axes(height):
    triangles = []
    # m² < c <= sqrt(2)*height for every primitive axis.
    for m in range(2, isqrt(isqrt(2*height*height)) + 1):
        for n in range(1 + m%2, m, 2):
            if gcd(m,n) != 1:
                continue
            a,b,c = m*m-n*n, 2*m*n, m*m+n*n
            if max(a,b) <= height:
                triangles.extend(((a,b,c),(b,a,c)))
    return np.array(triangles,dtype=np.int64)


def sift(curve, triangles, p, anchored):
    # L=b²/c². Pass poles of L and keep every projective ordinate root
    # at infinity. At finite S, (1-L)*S*(2*S-S²-L) is a square because
    # it equals ((1-L)*S)² times the radicand on that reflected edge.
    _,b,c = triangles.T
    inv = np.array([0,*[pow(u,-1,p) for u in range(1,p)]])
    Ls = (b%p * inv[c%p] % p)**2 % p
    used = np.unique(Ls)
    d,e = map(int,curve.degrees())
    mat = np.zeros((d+1,e+1),dtype=np.int64)
    for ex,v in curve.to_dict().items():
        mat[ex] = int(v)%p
    co = powers(p,d)[:,used].T @ mat % p
    on_plane = (co @ powers(p,e)) % p == 0
    y = np.arange(p)
    S = y*y%p if anchored else y
    square = np.zeros(p,dtype=bool)
    square[y*y%p] = True
    Lv = used[:,None]
    allowed = on_plane & square[S] & square[((1-Lv)*S*(2*S-S*S-Lv))%p]
    pass_L = np.zeros(p,dtype=bool)
    pass_L[used] = np.any(allowed,axis=1) | (co[:,-1]==0)
    return triangles[(c%p==0) | pass_L[Ls]]


def main():
    height = 10**6
    triangles = axes(height)
    assert len(triangles) == 357200
    branches = json.loads(Path('five_mirror_branches.json').read_text())
    result = {}
    models = Models()
    for row,data in branches.items():
        key = tuple(data['triple'])
        forms = plane_factors(key)
        result[row] = {}
        for i in sorted(map(int,data['all_place_witnesses'])):
            curve = axis_model(key,forms[i-1])
            left = triangles
            for p in primerange(3,1200):
                left = sift(curve,left,p,key[0]==560)
                if len(left)<=32:
                    break
            rational = fmpq_mpoly_ctx.get(curve.context().names()).from_dict(curve.to_dict())
            nroots = nboards = 0
            for a,b,c in left.tolist():
                roots = ratroots(coeffs(rational,[Fraction(b*b,c*c)]))
                nroots += len(roots)
                if not roots:
                    continue
                resolve = models.rational_fibre if key[0]==560 else models.compact_fibre
                complete,boards = resolve(key,Fraction(a,b))
                assert complete,(key,i,a,b)
                for entries,_ in boards:
                    xs = list(map(Fraction,entries))
                    assert len(set(xs))==7 and all(xs)
                    assert all(root(1+x*y) is not None for x,y in combinations(xs,2))
                    print('SEPTUPLE',xs,flush=True)
                    subprocess.run([sys.executable,str(REG.parent/'lean'/'make_submission.py'),
                                    *map(str,xs),'--out','FiveMirrorSubmission.lean'],check=True)
                    nboards += 1
            result[row][i] = dict(last_prime=int(p),exact_fibres=len(left),
                                  rational_ordinate_roots=nroots,ordinary_septuples=nboards)
            print(row,i,result[row][i],flush=True)
    Path('five_mirror_axis.json').write_text(json.dumps(dict(height=height,positive_axes=len(triangles),
                                                           rows=result),indent=2)+'\n')


if __name__=='__main__':
    main()
