"""Lift an identified boundary plane image to Q and correct its genus by exact delta invariants."""
import json
import sys
from itertools import combinations
from pathlib import Path
from flint import fmpz_mpoly_ctx as ZZ,nmod_mpoly_ctx as FF
from five_surface_zero_chart import setup,eliminate
from four_factored_resultant import irreducible_factors
from four_genus import get_genus,R

def run(rec,row):
    p=rec['p']; fixed=rec.get('fixed_label',0)
    if fixed==1:row=[(m,sorted(1-i if i in (0,1) else i for i in bb)) for m,bb in row]
    bc=ZZ.get(('b','u','v'));plane=ZZ.get(('b','u')); red=FF.get(('b','u'),p)
    x,qs=setup(row,bc);A,D,B,C=eliminate(qs);pt=rec['point']; b,u,v=(pt[n] for n in ('b','u','v'))
    def factors_through(f):
        return [h for h,_ in irreducible_factors(f) if not int(h(b,u,v))%p]
    left,right=map(factors_through,(A,D)); assert len(left)==len(right)==1
    f=left[0];g=right[0];elim=f.resultant(g,2) if f.degrees()[2] and g.degrees()[2] else (f if not f.degrees()[2] else g)
    print(json.dumps(dict(row=rec['row'],stage='norm',bidegree=list(map(int,elim.degrees()[:2])))),flush=True)
    eq=plane.from_dict({ij[:2]:c for ij,c in elim.to_dict().items()});from flint import nmod_mpoly
    H=nmod_mpoly(rec['plane'],red);match=[]
    for q,_ in irreducible_factors(eq):
        qbar=red.from_dict({ij:int(c)%p for ij,c in q.to_dict().items()})
        if not qbar%H:match.append(q)
    assert len(match)==1; q=match[0]
    data=dict(row=rec['row'],p=p,fixed_label=fixed,point=pt,stage='plane',equation=str(q),bidegree=list(map(int,q.degrees())),same_bidegree=list(q.degrees())==rec['bidegree'])
    print(json.dumps(data),flush=True); genus=get_genus(str(R.from_dict(q.to_dict())))
    print(json.dumps(data|dict(stage='genus',genus=genus)),flush=True)

if __name__=='__main__':
    rows=json.loads(Path('five_surface_rows.json').read_text()); index=int(sys.argv[1]); key=list(rows)[index]
    recs=[r for file in sys.argv[2:] for r in map(json.loads,Path(file).read_text().splitlines()) if r['row']==key and r['step']=='certificate']
    best=max(recs,key=lambda rec:(max(v['genus_lower'] for v in rec['projections']),-max(rec['bidegree'])))
    run(best,rows[key])
