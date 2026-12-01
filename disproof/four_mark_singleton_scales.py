"""Check the signed scale and the product when both Piezas edges are nonsquares."""
from four_mark_singleton_squares import R,D,census,tsv,fmpz_mpoly
from four_factored_resultant import irreducible_factors
from flint import fmpz_mpoly_ctx
import json
H=fmpz_mpoly_ctx.get(('u','k','r'));u,k,r=H.gens()
def split(form,fraction):
    f=fmpz_mpoly(form.replace('U','k'),H)
    n,d=fraction
    v=f.resultant(d*u-n,'k')
    A=R.from_dict({(i,l):a for (i,j,l),a in v.to_dict().items() if not j})
    (g,m),=[(g,m) for g,m in irreducible_factors(A) if g.degrees()[0]>0]
    assert g.degrees()[0]*m==f.degrees()[1]
    h=g.compose(R.gens()[0]**2,R.gens()[1])
    ds=[int(z.degrees()[0]) for z,e in irreducible_factors(h) if z.degrees()[0]>0 for _ in range(e)]
    d=int(f.degrees()[1])
    assert m==1 and sorted(ds)==[d,d]
    return dict(map_degree=m,signed_degrees=sorted(ds))
if __name__=='__main__':
    cache={};_,models,_,_=census();answers={}
    xs=tsv(D/'four_mark_priority.tsv')
    for key,v in json.load(open(D/'four_mark_singleton_squares.json')).items():
        if v['chart']!='S' and not all(s and len(s)==1 for s in v['degrees']):continue
        row=next(z for z in xs if z['row']==key)
        chart,_,fs=next(m for m in models[key] if m[1]==row['model'])
        tag=row['open_factor_ids']
        if tag not in cache:
            if chart=='P':
                n=(1+(r*r-1)*k)*((r-1)**2*k+2*r-1);den=k*(r-1)**2
            else:n=(k*r*r-1)*(k-1)*(r+1)**2;den=k*r*r-(1+r)**2
            cache[tag]=split(fs[tag],(n,den))
        answers[key]=cache[tag];print(key,cache[tag],flush=True)
    (D/'four_mark_singleton_scales.json').write_text(json.dumps(answers,indent=1)+'\n')

