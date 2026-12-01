"""Exact fibres of the rank-one diagonal genus-two quotient in 0,565,568,572."""
import json
from pathlib import Path
from cypari2 import Pari

HERE=Path(__file__).resolve().parent

def main():
    par=Pari(); par.default('nbthreads',1)
    k,r,s=map(par,('k','r','s'))
    F,plane,A,D,G,H=map(par,json.loads((HERE/'four_mark_diagonal.json').read_text()))
    original=json.loads((HERE.parent/'regconf/four_mark_batch/0,565,568,572/model.json').read_text())
    assert par(original['factors'][0])==F
    assert G.poldisc(r)==256*s*s*H
    small=s**6-4*s**5+4*s**4-4*s**3+8*s*s+16*s+4
    assert (8*s-8)**6*H.subst(s,s/(8*s-8))==65536*small
    assert small.poldisc()%5 and par.polisirreducible(small)
    disks={(x,y) for x in range(5) for y in range(5) if (small.subst(s,x)-y*y)%5==0}
    assert len(disks)==7 and disks=={(x%5,y%5) for x,y0 in ((-1,3),(0,2),(1,5),(2,6)) for y in (-y0,y0)}
    # The rank-one Coleman argument in the report proves completeness.
    xs={str(par(z)/(8*z-8)) for z in (-1,0,2)} | {'1/8'}
    assert xs=={'0','1/16','1/4','1/8'}
    projections=set()
    for centre in [None,*sorted(xs)]:
        cut=D if centre is None else A-par(centre)*D
        resultant=par.polresultant(plane,cut,k); assert resultant
        roots={str(v) for v in par.nfroots(None,resultant)};projections.update(roots)
        print('s',centre,'R',sorted(roots))
    assert projections=={'-3','0','1','5','9'}
    lifts=set()
    for R in projections:
        for rr in par.nfroots(None,(r-2)**2-par(R)*r*r):
            ff=F.subst(r,rr);assert ff
            lifts.update((str(rr),str(kk)) for kk in par.nfroots(None,ff))
    assert lifts=={('-1','1'),('1/2','0'),('1','1'),('2','0')}
    print('original affine candidates',sorted(lifts))

if __name__=='__main__':main()
