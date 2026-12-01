"""Ordinary good-prime constraints on the last anchored Jacobians and on the mate Prym."""
from collections import Counter
import json
from pathlib import Path
from mirror_compact_geometry import small_model
from mirror_planes import Pari,paired_quotient,sp,anchored,factors_for
from mirror_scan import integral,toric_factors
from cartier_factors import subset_sums
from cypari2 import PariError


def run(key,genus,other=None):
    par=Pari();par.allocatemem(128<<20,768<<20,silent=True)
    file=Path(__file__).with_name('.mirror-cache')/(key+'.json')
    index=1 if other else 0
    if file.exists():
        f=sp.sympify(json.loads(file.read_text())[index][0])
    else:
        f=factors_for(par,tuple(map(int,key.split(','))),anchored(par))[index][0]
    aux=paired_quotient(f) if other else None
    def model(f,names):
        F=small_model(par,par(str(f).replace('**','^')),names)
        return F,*map(par,names)
    curve=model(f,['u','y']);quot=model(aux,['L','y']) if aux is not None else None
    possible=set(range(1,genus-(other or 0)))
    for p0 in par.primes([13,151]):
        p=int(p0)
        def local(data,g):
            F,x,y=data
            if not (integral(par,F,x,y,p) or integral(par,F,y,x,p)):return None
            try:ds=toric_factors(par,F,x,y,p)
            except PariError as e:
                if 'stack overflows' not in str(e):raise
                return None
            return ds if sum(ds)==g else None
        base=local(quot,other) if quot else []
        if base is None:continue
        full=local(curve,genus)
        if full is None:continue
        c=Counter(full);c.subtract(base);assert all(m>=0 for m in c.values())
        prym=sorted(c.elements());possible &= subset_sums(prym)
        print(key,p,full,base,prym,sorted(possible),flush=True)
        if not possible:break


if __name__=='__main__':
    run('560,610,613',30,12)
    run('560,586,603',36)
    run('560,589,610',59)
