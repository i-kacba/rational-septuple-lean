from fractions import Fraction as F
import json
from math import prod
from pathlib import Path
import sys

from cypari2 import Pari

DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parent))
from scout_formulas import sqrtq, is_sq, SQUARE_DENOM, parse, check
from itertools import combinations

P=Pari()

rows=json.loads((DIR/'census.json').read_text())
for row in rows:
    xs=[F(x) for x in row['entries']]
    for i,j,k,l in row['structure']['piezas']:
        p=xs[i]*xs[j]; q=xs[k]*xs[l]; m=p*q
        r,s=sqrtq(1+p),sqrtq(1+q)
        assert (p*q-1)**2==4*(p+1)*(q+1)
        assert any(s==abs(r/(r+e)) for e in (-1,1))
        E=P.ellminimalmodel(P.ellinit([0,str(1+m),0,str(m),0]))
        print(row['id'],'p,q,r,s,M',p,q,r,s,m,'Ell.',[str(E[i]) for i in range(5)],'ellrank',P.ellrank(E),'elltors',P.elltors(E)[1],flush=True)
        # Kummer point check; first pair is u=ac, second is V=q*a/c.
        u=xs[i]*xs[k]; V=q*xs[i]/xs[k]
        for x in (u,V):
            assert is_sq(1+x) and is_sq(1+m/x) and is_sq(x*(1+x)*(x+m))
        assert is_sq(u*V/q)

for s1,s2 in ((SQUARE_DENOM[1],SQUARE_DENOM[2]),(SQUARE_DENOM[3],SQUARE_DENOM[4])):
    vals={*parse(s1),*parse(s2)}
    candidates=sorted((len(check(xs)),xs) for xs in combinations(sorted(vals),7))
    print('square denominator union',len(vals),'best misses',candidates[0][0], 'count',sum(k==candidates[0][0] for k,_ in candidates),flush=True)
