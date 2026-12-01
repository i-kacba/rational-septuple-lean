"""Definite norm and all rational exceptional fibres of the genus-nine projection."""
import json
from fractions import Fraction
from pathlib import Path
from flint import fmpz_mpoly_ctx as Context, fmpz_poly
from five_mirror_components import plane_factors


def main():
    f = plane_factors((560,603,610))[1]
    ctx = Context.get(('t','y'))
    t,y = ctx.gens()
    c = 1+2*y-y*y
    a = b = ctx.constant(0)
    for i in reversed(range(f.degrees()[0]+1)):
        coeff = ctx.from_dict({(0,j):v for (k,j),v in f.to_dict().items() if k==i})
        a,b = c*a+b,coeff-t*a
    assert a
    # Here t temporarily denotes L. Norm the linear remainder in X down
    # the quadratic relation X²-cX+L=0.
    F = b*b+c*a*b+t*a*a
    n=F.degrees()[0]
    coeffs=[ctx.from_dict({(0,j):v for (k,j),v in F.to_dict().items() if k==i}) for i in range(n+1)]
    def cover(d):
        return sum(h*(1+d*t*t)**(n-i) for i,h in enumerate(coeffs))
    physical=cover(1)
    unit,factors=cover(-2).factor()
    assert len(factors)==2 and all(m==1 for h,m in factors)
    h,h2=[v for v,m in factors]
    assert h.subs({'t':0})==h2.subs({'t':0})
    assert ctx.from_dict({(i,j):(-1)**i*v for (i,j),v in h.to_dict().items()})==h2
    # Undo the twist. For r²=-2, evaluate the rational factors at t/r.
    # Multiplication by (-2)^e clears denominators. A+rB and A-rB
    # give the factorization on the physical-axis chart L=1/(1+t²).
    e=(h.degrees()[0]+1)//2
    A=ctx.from_dict({(i,j):v*(-2)**(e-i//2) for (i,j),v in h.to_dict().items() if i%2==0})
    B=ctx.from_dict({(i,j):v*(-2)**(e-(i+1)//2) for (i,j),v in h.to_dict().items() if i%2})
    assert physical*(-2)**(2*e)==unit*(A*A+2*B*B)
    resultant=A.resultant(B,'y')
    assert resultant
    fac=fmpz_poly([resultant[i,0] for i in range(resultant.degrees()[0]+1)]).factor()[1]
    roots=[str(-q[0])+'/'+str(q[1]) for q,m in fac if q.degree()==1]
    assert sorted(map(Fraction,roots)) == [-1,0,1]
    out=dict(plane=str(f),physical_bidegree=list(map(int,physical.degrees())),A=str(A),B=str(B),scale=int(unit),
             power=int(2*e),axis_eliminant=[[str(q),int(m)] for q,m in fac],rational_axis=roots)
    print('Exceptional t:',roots,'eliminant degrees',[(q.degree(),m) for q,m in fac],flush=True)
    Path('five_mirror_nine.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    main()
