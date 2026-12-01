"""Recover the generic h-fibre in the function field of each rank-one factor."""
import json
import sys
from cypari2 import Pari
from flint import fmpq_mpoly, fmpq_mpoly_ctx
from four_low_physical import coeffs
from four_low_queue import ROOT
from four_rank_one_lifts import ROWS

def fibre(index):
    row,ident,*_=ROWS[index]
    m=json.loads((ROOT/row/'model.json').read_text())
    p=Pari()
    p.allocatemem(48<<20,512<<20,silent=True)
    h,k,r=map(p,['x','y','z'])
    curve=p(m['forms'][ident].replace('k','y').replace('r','z'))
    curve/=curve.pollead(k)
    K=p.Mod(k,curve)
    ctx=fmpq_mpoly_ctx.get(('h','k','r'))
    def convert(s):
        def evaluate(c):
            v=p(str(c).replace('k','y').replace('r','z'))
            return v.subst(k,K)
        return p.Polrev([evaluate(c) for c in coeffs(fmpq_mpoly(s,ctx))],h)
    i,j,_=m['pairs'][ident][0]
    a,b=[convert(s) for s in (m['systems'][0][i],m['systems'][1][j])]
    while b:
        b/=b.pollead(h)
        a,b=b,a%b
    print('gcd',a.poldegree(h),flush=True)
    G=[str(a.polcoef(i,h).lift()).replace('y','k').replace('z','r') for i in range(int(a.poldegree(h))+1)]
    (ROOT/row/'rank_one_h.json').write_text(json.dumps(G,indent=2))
    print(G,flush=True)
if __name__=='__main__':fibre(int(sys.argv[1]))
