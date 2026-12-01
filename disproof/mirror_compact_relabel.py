"""Exact mirror relabellings on the Laurent equations before projection."""
from itertools import permutations,product
import json
from mirror_planes import ROOT
import flint


def relabel(f, perm, signs):
    ctx=f.context();terms={}
    for exps,c in f.terms():
        powers=[exps[0],0,0,0]
        for j,s in enumerate(signs):
            e=exps[j+1]
            powers[perm[j]+1]=s*e
            if s==-1:powers[0]+=e
        terms[tuple(powers)]=int(c)
    minima=[min(k[i] for k in terms) for i in range(4)]
    g=ctx.from_dict({tuple(k[i]-minima[i] for i in range(4)):c for k,c in terms.items()})
    return g if g.leading_coefficient()>0 else -g


def equivalences(first,second):
    ctx=flint.fmpz_mpoly_ctx.get(('L','u','v','w'))
    def forms(key):
        d=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
        return [flint.fmpz_mpoly(s,ctx) for s in d['remaining']]
    a,b=forms(first),forms(second)
    target=sorted(str(relabel(f,(0,1,2),(1,1,1))) for f in b)
    for perm in permutations(range(3)):
        for signs in product((1,-1),repeat=3):
            test=sorted(str(relabel(f,perm,signs)) for f in a)
            if test==target:yield perm,signs


if __name__=='__main__':
    for a,b in [('581_601_613','581_602_613'),('581_601_614','581_602_615'),('581_601_615','581_602_614')]:
        print(a,b,list(equivalences(a,b)))
