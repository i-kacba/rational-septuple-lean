"""Rank and torsion of quadratic genus-one projections in the expensive-end cohort."""
import json
from itertools import product
from fractions import Fraction
from pathlib import Path
from cypari2 import Pari
from flint import fmpq
from four_height import R,root,ratroots,fmpq_mpoly,fmpq_poly
from four_low_exceptions import pol
from four_low_queue import ROOT,ledger_exclusions
from four_piezas_plane import make_chart,make
from four_low_lifts import decode
P=Pari();P.default('nbthreads',1)
def analyze(key,ident,f,dkms):
    reverse=f.degrees()[0]!=2
    if reverse:f=R.from_dict({(j,i):v for (i,j),v in f.to_dict().items()})
    cf={i:fmpq_poly([f.to_dict().get((i,j),0) for j in range(int(f.degrees()[1])+1)]) for i in range(3)}
    disc=cf[1]**2-4*cf[2]*cf[0];unit,factors=disc.factor();sqfree=fmpq_poly([unit]);exception=set(ratroots(cf[2]))
    for h,m in factors:
        if m%2:sqfree*=h
        if m>=2:exception.update(ratroots(h))
    assert 3<=sqfree.degree()<=4
    q=P.Polrev([P(str(c)) for c in sqfree.coeffs()])
    E=P.ellinit(P.ellfromeqn(P('y')**2-q));E=E.ellminimalmodel()[0]
    rank=E.ellrank();tors=E.elltors()
    out=dict(ordinate='r' if not reverse else ('U' if dkms else 'k'),squarefree=str(q),jacobian=list(map(int,E[:5])),
             rank_bounds=list(map(int,rank[:2])),torsion=int(tors[0]))
    if rank[1]:return out
    pts=set()
    inf=1 if sqfree.degree()==3 else (2 if root(Fraction(str(sqfree.leading_coefficient()))) is not None else 0)
    for bound in (20,1000,100000):
        pts.update(tuple(Fraction(str(c)) for c in pair) for pair in P.hyperellratpoints(q,bound) if len(pair)==2)
        if inf+len(pts)==tors[0]:break
    out.update(points=sorted([list(map(str,v)) for v in pts]),infinity=inf)
    if inf+len(pts)!=tors[0]:return out
    # A rational point identifies the smooth projective genus-one model with its Jacobian.
    values={x for x,y in pts}|exception;pairs=[]
    for t in values:
        a=fmpq(*t.as_integer_ratio())
        for h in ratroots(fmpq_poly([cf[i](a) for i in range(3)])):
            u,r=(t,h) if reverse else (h,t)
            if r in (-1,0,1) or not u:continue
            if dkms:
                if not root(u):continue
            else:
                if r==Fraction(1,2) or u==1:continue
                a,b=r*r-1,(2*r-1)/(r-1)**2
                if a*u==b or not root(1+a*u) or not root(1+b/u):continue
            pairs.append((r,u))
    if dkms:
        from four_expensive_mixed import decode as recover
        trace=[v for r,u in pairs for v in recover(key,r,u)]
    else:
        _,X,D=make_chart();row=tuple(map(int,key.split(',')));chart=(*make(row,X,D),X,D)
        trace=[v for r,k in pairs for v in decode(row,r,k,chart)]
    out.update(pairs=[list(map(str,v)) for v in pairs],trace=trace,
               excluded=not any(v.get('ordinary') and v.get('marks') and v.get('squares')==21 for v in trace))
    return out
def main():
    file=ROOT/'expensive_elliptic.json';rec=json.loads(file.read_text()) if file.exists() else {}
    for key in json.loads((ROOT/'expensive_order.json').read_text()):
        p=ROOT/key
        if not (p/'expensive.log').exists():continue
        dkms=key.startswith('315,')
        model=p/('dkms_model.json' if dkms else 'model.json')
        if not model.exists():continue
        m=json.loads(model.read_text());geometry=p/'geometry.json';geo=json.loads(geometry.read_text()) if geometry.exists() else {}
        for ident,s in m['forms'].items():
            if ident in ledger_exclusions(key) or ident in rec.get(key,{}):continue
            v=geo.get(ident,{})
            if dkms and (p/(ident+'.dkms.json')).exists():v=json.loads((p/(ident+'.dkms.json')).read_text())
            g=v.get('genus',{})
            if not(g.get('low')==g.get('high')==1) or v.get('exceptional') or v.get('projection_certificate') or v.get('all_height') or v.get('method')=='generic guard and exceptional fibres':continue
            f=fmpq_mpoly(s.replace('U','k'),R)
            if 2 not in f.degrees():continue
            ans=analyze(key,ident,f,dkms)
            rec.setdefault(key,{})[ident]=ans
            tmp=file.with_suffix('.tmp');tmp.write_text(json.dumps(rec,indent=1));tmp.replace(file)
            print(key,ident,ans['rank_bounds'],ans.get('excluded'),flush=True)
if __name__=='__main__':main()

