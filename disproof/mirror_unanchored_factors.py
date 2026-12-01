"""Finite-field components of the necessary (L,X) projections, after guard removal."""
from itertools import combinations
import json
from pathlib import Path
import sys
import flint
from mirror_planes import ROOT

def strip(f, divisors):
    for a in divisors:
        while f:
            g, r = divmod(f,a)
            if r: break
            f=g
    return f

def factors(key,prime):
    d=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
    l,x=d['projection'];y=d['middle_variable'];z=d['last_variable']
    ctx=flint.nmod_mpoly_ctx.get((l,x,y,z),prime) if prime else flint.fmpz_mpoly_ctx.get((l,x,y,z))
    poly=flint.nmod_mpoly if prime else flint.fmpz_mpoly
    L,X,Y,Z=ctx.gens()
    forms=[poly(s,ctx) for s in d['remaining']]
    guards=[L,1-L,X,X-1,X-L,X**2-L,Y,Y-1,Y-L,Y*Y-L,X-Y,X*Y-L]
    mid=[f for f in forms if f.degrees()[3]==0]
    active=[f for f in forms if f.degrees()[3]>0]
    mid += [a.resultant(b,3) for a,b in combinations(active,2)]
    mid=[strip(f,guards) for f in mid if f]
    plains=[f for f in mid if f.degrees()[2]==0]
    active=[f for f in mid if f.degrees()[2]>0]
    # A true lifted point lies on every projected resultant.
    target=ctx.drop_gens((y,z)); answer=target.constant(0)
    for f in plains:answer=answer.gcd(f.project_to_context(target))
    for a,b in combinations(active,2):
        res=a.resultant(b,2).project_to_context(target)
        answer=answer.gcd(res)
    L,X=target.gens();answer=strip(answer,[L,1-L,X,X-1,X-L,X**2-L])
    return answer.factor()[1]

if __name__=='__main__':
    prime=int(sys.argv[1])
    for key in sys.argv[2:]:
        fs=factors(key,prime)
        print(key,prime,[(f.degrees(),m) for f,m in fs],flush=True)
        if not prime:
            file=Path(__file__).with_name('.mirror-cache')/('compact_'+key+'.json')
            file.write_text(json.dumps([(str(f),m) for f,m in fs]))
