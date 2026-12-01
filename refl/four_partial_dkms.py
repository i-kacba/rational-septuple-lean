"""Complete the older (v,u) chart in its own height on the three formerly partial DKMS rows."""
from fractions import Fraction
from flint import fmpq
import json
import numpy as np
from sympy import primerange
from four_expensive_mixed import decode
from four_dkms_sieve import mp_roots
from four_height import R, fmpq_mpoly
from four_physical_masks import powers
from four_low_queue import ROOT,join,component_exclusions
from four_low_batch import H
from math import isqrt

ROWS = ('315,316,560,579','315,567,580,606','315,567,582,606')

def substitute(f):
    # u=a², v=U=a²/r². Remove powers of r and a, both nonzero on the ordinary chart.
    terms={(j-2*i,2*i):c for (i,j),c in f.to_dict().items()}
    h=min(i for i,j in terms); k=min(j for i,j in terms)
    return R.from_dict({(i-h,j-k):c for (i,j),c in terms.items()})

def candidates(g,bound):
    n,d=np.indices((bound,bound),dtype=np.int64)+1
    keep=(np.gcd(n,d)==1)&(n!=d);n=n[keep];d=d[keep]
    dr,da=map(int,g.degrees());cf=g.to_dict()
    for p in primerange(3,398):
        if not len(n):break
        c=np.zeros((dr+1,da+1),dtype=np.int64)
        for (i,j),v in cf.items():c[i,j]=int(v)%p
        pairs=(powers(p,dr).T@c%p)@powers(p,da)%p==0
        rr,aa=np.indices((p,p),dtype=np.int64);aa=aa**2%p
        sq=np.zeros(p,dtype=bool);sq[np.arange(p)**2%p]=True
        # D*r²/(1+r)² = (u-1)(u-r²)(u-(1+r)²).
        pairs[:p,:p]&=sq[((aa-1)*(aa-rr*rr)%p)*(aa-(1+rr)**2)%p]
        possible=np.any(pairs,axis=0);inv=np.array([0,*[pow(i,-1,p) for i in range(1,p)]])
        vals=np.where(d%p,(n%p)*inv[d%p]%p,p);keep=possible[vals];n=n[keep];d=d[keep]
    return [Fraction(int(a),int(b)) for a,b in zip(n,d)]

def low_components(key,active,guard):
    from four_low_exceptions import pol
    from four_height import ratroots
    from four_pool_genus import forms
    from four_pool_inventory import REG,tag
    old=json.loads((REG/key/'model.json').read_text());U,r=R.gens();out={}
    for f in forms(old):
        if max(f.degrees())>3 or not (U*r*(r-1)*(U-1)*(U-r))%f:continue
        pullback=f.compose(U,U*r*r);pairs=set();common=False
        for g,_ in pullback.factor()[1]:
            if not guard%g:continue
            if g.degrees()[0]==0:
                for rr in ratroots(pol(g,1)):
                    for F in active:
                        if not F%g:common=True;continue
                        pairs.update((rr,u) for u in mp_roots(F,rr))
            elif g.degrees()[0]==1:
                for F in active:
                    res=g.resultant(F,'k')
                    if not res:common=True;continue
                    for rr in ratroots(pol(res,1)):
                        pairs.update((rr,u) for u in mp_roots(g,rr) if not F(fmpq(*u.as_integer_ratio()),fmpq(*rr.as_integer_ratio())))
            else:common=True
        if common:continue
        candidates=sorted((rr,u) for rr,u in pairs if guard(fmpq(*u.as_integer_ratio()),fmpq(*rr.as_integer_ratio())))
        trace=[t for rr,u in candidates for t in decode(key,rr,u)]
        out[tag(str(f))]=dict(pairs=[[str(rr),str(u)] for rr,u in candidates],trace=trace,excluded=not any(t['ordinary'] and t['marks'] and t['squares']==21 for t in trace))
    return out

def run(key):
    directory=ROOT/key;model=json.loads((directory/'dkms_model.json').read_text());k,r=R.gens()
    guard=k*r*(r-1)*(r+1)*(2*r+1)*(r+2)*(k-1)*(r*r*k-1)*(r*r*k-(1+r)**2)
    factors={};traces=[];active=[]
    for ident,s in model['forms'].items():
        f=fmpq_mpoly(s.replace('U','k'),R)
        if not guard%f:continue
        active.append(f)
        g=substitute(f);assert g.degrees()[0]>0,(key,ident,g)
        aa=candidates(g,isqrt(H));pairs=[]
        for a in aa:
            for rr in mp_roots(g,a):
                if rr in (0,-1,1):continue
                U=(a/rr)**2
                at=(fmpq(*U.as_integer_ratio()),fmpq(*rr.as_integer_ratio()))
                assert f(*at)==0 and a*a==rr**2*U
                if not guard(*at):continue
                pairs.append([str(rr),str(U)]);traces.extend(decode(key,rr,U))
        print(key,ident,len(aa),'ratios to factor,',len(pairs),'pairs',flush=True)
        factors[ident]=dict(surviving_ratios=len(aa),pairs=pairs)
    low=low_components(key,active,guard)
    hits=[t for t in traces+[q for record in low.values() for q in record['trace']] if t['ordinary'] and t['marks'] and t['squares']==21]
    out=directory/'partial_u.json';tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(row=key,height=H,coordinate='u=r^2*U',factors=factors,low_components=low,trace=traces,hits=hits),indent=1));tmp.replace(out)

def replay():
    from math import gcd
    from four_height import root
    small={Fraction(n,d) for n in range(1,13) for d in range(1,13) if n!=d and gcd(n,d)==1}
    for key in ROWS:
        directory=ROOT/key;rec=json.loads((directory/'partial_u.json').read_text())
        model=json.loads((directory/'dkms_model.json').read_text())
        if (directory/'dkms_result.json').exists():
            result=json.loads((directory/'dkms_result.json').read_text())
        else:result={}
        for ident,record in rec['factors'].items():
            f=fmpq_mpoly(model['forms'][ident].replace('U','k'),R);g=substitute(f)
            mask=set(candidates(g,12))
            for a in small:
                for rr in mp_roots(g,a):
                    if not rr:continue
                    u=(a/rr)**2;D=(rr**2*u-1)*(u-1)*(rr**2*u-(1+rr)**2)*(1+rr)**2
                    if root(D) is not None:assert a in mask
            stored={(Fraction(r),Fraction(u)) for r,u in record['pairs']}
            for r,u in result.get('factors',{}).get(ident,{}).get('pairs',[]):
                rr,U=Fraction(r),Fraction(u);t=rr**2*U
                if not (rr*U*(rr-1)*(rr+1)*(2*rr+1)*(rr+2)*(U-1)*(t-1)*(t-(1+rr)**2)):continue
                if max(t.numerator,t.denominator)>H:continue
                D=(t-1)*(U-1)*(t-(1+rr)**2)*(1+rr)**2
                if root(D) is not None:assert (rr,U) in stored
        assert not rec['hits'] or all(t['ordinary'] and t['squares']==21 and t['marks'] for t in rec['hits'])
        print(key,'independent small-height fibres and signed-chart checkpoints replayed',flush=True)

def publish():
    def record(rows):
        for row in rows:
            if row['family']!='four marks' or row['key'] not in ROWS:continue
            file=ROOT/row['key']/'partial_u.json';data=json.loads(file.read_text())
            for ident,proof in data['low_components'].items():
                method='signed-chart intersection and exact exceptional fibres'
                if proof['excluded'] and (method,str(file)) not in component_exclusions(row).get(ident,[]):
                    row['excluded_components']='; '.join(filter(None,[row['excluded_components'],f'{ident}:{method}:{file}']))
        return True
    join(record)

if __name__=='__main__':
    import sys
    if '--replay' in sys.argv:replay()
    else:
        for key in ROWS:run(key)
        publish()
