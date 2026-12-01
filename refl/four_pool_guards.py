"""Recover the named plane chart divisors omitted from older factored-resultant records."""
import json
from itertools import product
from pathlib import Path
from flint import fmpq_mpoly_ctx,fmpq_mpoly
from four_height import EXCLUDED
from four_low_queue import ROOT
C=fmpq_mpoly_ctx.get(("h","k","r"))
DEST=Path("four_pool_guards.json")
def collect(model):
    if 'removed_plane_guards' in model:return model['removed_plane_guards']
    sides=[[fmpq_mpoly(s,C) for s in side] for side in model['systems']]
    removed=[]
    for s in sorted(EXCLUDED):
        g=fmpq_mpoly(s,C);axis='k' if g.degrees()[1] else 'r'
        assert g.degrees()[C.names().index(axis)]==1
        # The resultant with the linear chart divisor is substitution in
        # its function field, up to a nonzero function of the free parameter.
        # Preserve the original homogeneous h degrees to include infinity.
        spec=[[(int(f.degrees()[0]),f.resultant(g,axis)) for f in side] for side in sides]
        def common(aa,bb):
            a,A=aa;b,B=bb
            if not a:return bool(b and not A)
            if not b:return not B
            if not A or not B:return True
            return (A.degrees()[0]<a and B.degrees()[0]<b) or A.gcd(B).degrees()[0]>0
        if any(common(a,b) for a,b in product(*spec)):removed.append(s)
    return removed
def main():
    memo=json.loads(DEST.read_text()) if DEST.exists() else {}
    for p in sorted(ROOT.glob('*/model.json')):
        m=json.loads(p.read_text());key=m['row']
        if key in memo:continue
        memo[key]=collect(m)
        tmp=DEST.with_suffix('.tmp');tmp.write_text(json.dumps(memo));tmp.replace(DEST)
    print("recovered raw plane chart divisors on",len(memo),"models",flush=True)
if __name__=="__main__":main()
