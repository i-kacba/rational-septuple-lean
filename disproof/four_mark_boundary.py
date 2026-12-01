"""FLINT elimination of the DKMS conic in the row with marks 315,316,560,579."""
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'refl/.four-python'),str(ROOT/'regconf')]
import four_mark_batch as reg

ROW = (315,316,560,579)
TAG = 'c66eee5e1bfdb973'


def main():
    model = json.loads((ROOT/'regconf/four_mark_batch/315,316,560,579/model.json').read_text())
    assert model['chart']=='dkms' and model['variables']==['v','u']
    R = reg.fmpq_mpoly_ctx.get(('v','u'))
    v,u = R.gens()
    assert reg.fmpq_mpoly(model['factors'][10],R)==(v-u)**2-2*u*v*(u+v)+(u*v)**2
    expected = {(Fraction(25,4),Fraction(25,49)),(Fraction(1),Fraction(1,4))}
    pairs = reg.rational_boundary_sieve(ROW,'vieta')
    assert set(pairs)==expected | {(b,a) for a,b in expected}
    print('admissible projected pairs',pairs)
    _,_,_,_,equations,_,_,E,_,_,_ = reg.dkms_parts(ROW)
    x = reg.fmpq_poly([0,1])
    for v,u in pairs:
        if 1 in (u,v):
            continue
        z = (u*v/(u-v))**2
        assert z==Fraction(25,81)
        at = dict(u=u,v=v,z=z)
        first = reg.substitute(E,at)
        gcd = reg.fmpq_poly()
        for f in equations:
            h = reg.substitute(f,at)
            if h:
                cut = reg.resultant_polynomial(first,h,'e') if h.degrees()[0]>0 else h
                gcd = gcd.gcd(reg.polynomial(cut,1))
        assert 567*gcd==(x-1)**8*(567*x*x+366*x-308)
        print('specialized gcd in the exterior coordinate',v,u,gcd)


if __name__=='__main__':
    main()
