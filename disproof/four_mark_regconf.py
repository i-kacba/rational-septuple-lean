"""Exact genera of the small projections in the regconf four-mark batch."""
import sys
from flint import fmpz_mpoly as poly, fmpz_mpoly_ctx as ctx
from four_mark_factors import ROOT, REFL, load, json
sys.path.insert(0,str(REFL))
from four_genus import get_genus

def main():
    memo={}
    for path in sorted((ROOT/'regconf/four_mark_batch').glob('*/model.json')):
        d=load(path)
        ring=ctx.get(tuple(d['variables']))
        for i,s in enumerate(d['factors'] or []):
            f=poly(s,ring);a,b=map(int,f.degrees())
            if min(a,b)<2 or (min(a,b)>6 and (a-1)*(b-1)>60):continue
            g=str(ctx.get(('k','r')).from_dict(f.to_dict()))
            if g not in memo:memo[g]=get_genus(g)
            print(json.dumps([path.parent.name,i,[a,b],memo[g]['low'],memo[g]['high'],memo[g]['abs_certificate']]),flush=True)
if __name__=='__main__':main()
