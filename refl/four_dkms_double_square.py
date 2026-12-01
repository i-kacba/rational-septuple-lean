"""Exclude signed DKMS components by incompatible square classes of U or the scale."""
import json
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod
from flint import fmpz_mpoly, fmpz_poly
from four_resultant_divisors import C, k as U, r
from four_height import tag
from four_low_queue import ROOT, join

def certificates():
    b = 1+r
    a = U*r
    scale = (r*r*U-1)*(U-1)*(r*r*U-b*b)*b*b
    proofs = {}
    for sign in (-1,1):
        denominator = a*a-2*sign*a*b-b*b
        numerator = b*b*a*(a+sign*b)*(2*a-b)
        identity = U*scale*denominator**2-2*numerator**2
        # With b nonzero, denominator=0 would make (a/b-sign)^2=2.
        assert denominator == (a-sign*b)**2-2*b*b
        for f, _ in identity.factor()[1]:
            if min(f.degrees())<=0:continue
            assert not identity % f
            form=str(f).replace('k','U')
            proofs[tag(form)]=dict(form=form,sign=sign,numerator=str(numerator).replace('k','U'),denominator=str(denominator).replace('k','U'))
    return proofs

@lru_cache(maxsize=None)
def linear_square_obstruction(form):
    f=fmpz_mpoly(form.replace('U','k'),C)
    if f.degrees()[0]!=1 or f.degrees()[1]<1:return
    cs=f.to_dict()
    b,a=[fmpz_poly([cs.get((i,j),0) for j in range(f.degrees()[1]+1)]) for i in (0,1)]
    if not b or a.gcd(b).degree()>0:return
    top,nf=(-b).factor();bottom,df=a.factor()
    if any(n%2 for _,n in [*nf,*df]):return
    constant=Fraction(int(top),int(bottom))
    if constant>0 and all(isqrt(x)**2==x for x in constant.as_integer_ratio()):return
    numerator,denominator=[prod((p**(n//2) for p,n in fac),start=fmpz_poly([1])) for fac in (nf,df)]
    assert -b*denominator**2*constant.denominator==a*numerator**2*constant.numerator
    return dict(form=form,square='U',constant=str(constant),numerator=str(numerator),denominator=str(denominator))

def main():
    proofs=certificates();matched={}
    for path in ROOT.glob('*/dkms_model.json'):
        m=json.loads(path.read_text());entries={}
        for ident,s in m['forms'].items():
            cert=proofs.get(ident) or linear_square_obstruction(s)
            if cert:
                assert s==cert['form']
                entries[ident]=cert
        if entries:matched[m['row']]=entries
    assert {'91a40d03ec7cb46a','fe0a2bf7d7294478'}<=matched['315,561,562,597'].keys()
    dest=ROOT/'dkms_double_square.json';temp=dest.with_suffix('.tmp')
    temp.write_text(json.dumps(matched,indent=2));temp.replace(dest)
    def publish(rows):
        for row in rows:
            if row['family']!='four marks' or row['claimed_by']!='refl':continue
            for ident in matched.get(row['key'],{}):
                proof=matched[row['key']][ident]
                method='inconsistent square classes of U and scale'
                if proof.get('square')=='U':
                    method='U is twice a nonzero square' if proof['constant']=='2' else 'U is '+proof['constant']+' times a nonzero square'
                part=f'{ident}: {method}: {dest}'
                if part not in row['excluded_components'].split('; '):
                    row['excluded_components']='; '.join(filter(None,[row['excluded_components'],part]))
        return True
    join(publish)
    for k,data in matched.items():print(k,*data)

if __name__=='__main__':main()
