"""Ramification genus and ordinary Frobenius dimensions of exact compact plane factors."""
from math import gcd
import sys
import flint
import json
from pathlib import Path
from mirror_genus import Projection
from mirror_planes import Pari,ROOT
from mirror_scan import integral,toric_factors
from cartier_factors import subset_sums


def small_model(par,F,names):
    ctx=flint.fmpz_mpoly_ctx.get(names)
    f=flint.fmpz_mpoly(str(F),ctx)
    # A non-invariant component of f(x²,y)=0 maps birationally to f=0 if
    # the exact factorization consists of its two sign conjugates.
    for ix in (1,0):
        lifted=ctx.from_dict({tuple(k*(2 if j==ix else 1) for j,k in enumerate(ij)):int(c)
                              for ij,c in f.terms()})
        fac=lifted.factor()[1]
        if len(fac)!=2 or any(e!=1 for _,e in fac):continue
        h=fac[0][0];conj=ctx.from_dict({ij:int(c)*(-1)**ij[ix] for ij,c in h.terms()})
        if conj not in (fac[1][0],-fac[1][0]):continue
        assert h*conj in (lifted,-lifted)
        f=h;print('birational signed coordinate',names[ix],f.degrees(),flush=True)
    terms=list(f.terms())
    widths={}
    for a in range(-2,3):
        for b in range(-2,3):
            if gcd(a,b)!=1:continue
            vals=[a*i+b*j for (i,j),_ in terms];widths[a,b]=(max(vals)-min(vals),min(vals))
    _,_,aa,bb=min((widths[a][0]**2*widths[b][0],widths[a][0],a,b) for a in widths for b in widths
                  if abs(a[0]*b[1]-a[1]*b[0])==1)
    i0,j0=widths[aa][1],widths[bb][1]
    form=ctx.from_dict({(aa[0]*i+aa[1]*j-i0,bb[0]*i+bb[1]*j-j0):int(c) for (i,j),c in terms})
    reduced=par(str(form));print('unimodular exponents',aa,bb,'bidegree',form.degrees(),flush=True)
    return reduced


def analyze(key,path):
    par=Pari();par.allocatemem(128<<20,768<<20,silent=True)
    data=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
    l,v=map(par,data['projection'])
    equation=Path(path).read_text() if Path(path).exists() else json.loads((ROOT/'disproof'/'mirror_compact_planes.json').read_text())[key][path]
    F=par(equation);print(key, 'degree', F.poldegree(l),F.poldegree(v),flush=True)
    reduced=small_model(par,F,data['projection'])
    genus=Projection(par,reduced,v,l).genus()
    print('genus',genus,flush=True)
    possible=set(range(1,genus))
    for p in (13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        if not (integral(par,reduced,l,v,p) or integral(par,reduced,v,l,p)):continue
        ds=toric_factors(par,reduced,l,v,p)
        if sum(ds)!=genus:continue
        possible &= subset_sums(ds)
        print('ordinary',p,ds,'possible dimensions',sorted(possible),flush=True)
        if not possible:break


if __name__=='__main__':analyze(sys.argv[1],sys.argv[2])
