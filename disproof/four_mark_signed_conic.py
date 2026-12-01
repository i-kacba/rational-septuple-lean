"""All-height torsion obstruction and exceptional fibres on a signed DKMS genus-zero factor."""
from fractions import Fraction
from itertools import product
from four_mark_omissions import ROOT, json, Pari
from flint import fmpz_mpoly_ctx,fmpz_mpoly

ROW='315,561,596,597'
TAG='6a35dfa1d8cbadd2'

def exceptional():
    model=json.loads((ROOT/'refl/four_low_batch'/ROW/'dkms_model.json').read_text())
    assert model['distinguished']==3 and model['forms'][TAG]=='3*U*r^3 + U*r^2 - r^3 - 2*r - 1'
    src=fmpz_mpoly_ctx.get(('d','U','r'));ring=fmpz_mpoly_ctx.get(('d','r'))
    d,r=ring.gens();num=r**3+2*r+1;den=r*r*(3*r+1);guard=r*d-2*r*r+r+1
    def at(s):
        F=fmpz_mpoly(s,src);m=F.degrees()[1]
        return sum(c*d**i*num**j*den**(m-j)*r**k for (i,j,k),c in F.to_dict().items())
    sides=[[at(s) for s in side] for side in model['systems']]
    par=Pari();par.default('nbthreads',1);par.allocatemem(128<<20,512<<20,silent=True)
    rs=set()
    for a,b in product(*sides):
        while not a%guard:a=a//guard
        while not b%guard:b=b//guard
        res=a.resultant(b,'d');assert res
        h=par.Polrev([int(res[0,i]) for i in range(res.degrees()[1]+1)])
        roots={Fraction(str(z)) for z in par.nfroots(None,h)};rs.update(roots);print('residual',res.degrees()[1],sorted(roots),flush=True)
    return rs

if __name__=='__main__':
    assert exceptional()=={Fraction(-3),Fraction(-1),Fraction(-1,2),Fraction(-1,3),Fraction(0),Fraction(1)}
    p=Pari();E=p.ellinit([0,27,0,136,192])
    assert list(E.ellrank()[:2])==[0,0]
    torsion=E.elltors();assert list(torsion[1])==[4]
    assert {int(E.ellmul(torsion[2][0],i)[0]) for i in range(1,4)}=={-4,-3}
    print('exceptional parameters verified; rank 0, finite torsion abscissae -4 and -3')
