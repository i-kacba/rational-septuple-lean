"""Plane normalization genera for the pool inventory; recompute new regconf models on demand."""
import json,re,subprocess,sys
from math import gcd
from fractions import Fraction
from pathlib import Path
from flint import fmpq,fmpq_poly,fmpq_mpoly,fmpq_mpoly_ctx
from four_height import R,tag,area_bound
from four_genus_bound import bound,high_genus_bound
from four_branch import absolute
from four_genus import get_genus

CACHE=Path('four_pool_genera.json')
def forms(model):
    ctx=fmpq_mpoly_ctx.get(tuple(model['variables']))
    for s in model['factors'] or []:
        f=R.from_dict(fmpq_mpoly(s,ctx).to_dict());f=f/f.leading_coefficient()
        # Primitive positive integral normalization for a model-independent genus key.
        from math import lcm
        den=lcm(*(int(c.denominator) for c in f.coeffs()))
        yield f*den
def translate(f,axis,value):
    k,r=R.gens();v=fmpq(*Fraction(value).as_integer_ratio())
    return f.compose(k+v,r) if axis==0 else f.compose(k,r+v)
def reverse(f,axis):
    d=f.degrees()[axis]
    return R.from_dict({(d-i,j) if axis==0 else (i,d-j):c for (i,j),c in f.to_dict().items()})
def delta_at(f,depth=0):
    terms=f.to_dict();m=min(i+j for i,j in terms)
    if m<2:return 0
    assert depth<64
    delta=m*(m-1)//2
    vertical=R.from_dict({(i,i+j-m):v for (i,j),v in terms.items()})
    delta+=finite_centres(vertical,depth+1)
    other=R.from_dict({(j,i+j-m):v for (i,j),v in terms.items()})
    return delta+delta_at(other,depth+1)
def finite_centres(f,depth):
    co={}
    for (i,j),c in f.to_dict().items():co.setdefault(j,{})[i]=c
    def poly(t):return fmpq_poly([t.get(i,0) for i in range(max(t)+1)])
    c0=poly(co[0]);delta=0
    for fac,n in c0.factor()[1]:
        if n<2:continue
        degree=fac.degree()
        if degree==1:
            delta+=delta_at(translate(f,0,Fraction(str(-fac[0]/fac[1]))),depth)
        else:
            # At any geometric root of fac the multiplicity is min_j(j+ord_fac c_j).
            m=n
            for j in sorted(co):
                if not j:continue
                if j>=m:break
                p=poly(co[j]);v=0
                while p and not p%fac:v+=1;p=p//fac
                m=min(m,j+v)
            delta+=degree*m*(m-1)//2
    return delta
def quick_upper(f):
    dk,dr=map(int,f.degrees());delta=0
    for x in (None,0,1,-1,2,Fraction(1,2),-2):
        t=reverse(f,1) if x is None else translate(f,1,x)
        delta+=finite_centres(t,0)+delta_at(reverse(t,0))
    return int(max(0,min(area_bound(f),(dk-1)*(dr-1)-delta)))
def abs_witness(s):
    f=fmpq_mpoly(s,R);dk,dr=map(int,f.degrees());idx=gcd(dk,dr)
    if idx==1:return "coprime projection degrees"
    for r0 in range(-2,5):
        h=f.subs({'r':r0})
        if h.degrees()[0]!=dk:continue
        for fac,n in h.factor()[1]:
            if n==1:idx=gcd(idx,int(fac.degrees()[0]))
        if idx==1:return "coprime degrees of rational divisors"
    return absolute(s)
def calculate(s):
    f=fmpq_mpoly(s,R);dk,dr=map(int,f.degrees())
    if not min(dk,dr):
        return dict(low=0,high=0,exact=True,method="geometric line")
    if min(dk,dr)==1:
        return dict(low=0,high=0,exact=True,method="rational projection")
    known=Path("four_genera",tag(s)+".json")
    if known.exists():
        g=json.loads(known.read_text());g["abs_certificate"]=g["abs_certificate"] or absolute(s)
        if g["abs_certificate"]:return g
    # Degree-two projection gives a quadratic function field directly.
    if min(dk,dr)==2:
        if dk!=2:f=R.from_dict({(j,i):c for (i,j),c in f.to_dict().items()})
        ds=f.discriminant('k');cs={j:c for (i,j),c in ds.to_dict().items()}
        disc=fmpq_poly([cs.get(i,0) for i in range(max(cs)+1)])
        n=sum(p.degree() for p,m in disc.factor()[1] if m%2)
        return dict(low=max(0,(n-1)//2),high=max(0,(n-1)//2),exact=True,method="squarefree quadratic discriminant; geometric genus")
    if max(dk,dr)<46 and min(dk,dr)<=20:
        try:
            result=subprocess.run([sys.executable,'-B',__file__,'--exact'],input=s,text=True,
                stdout=subprocess.PIPE,timeout=22,check=True)
            g=json.loads(result.stdout)
            g["abs_certificate"]=g["abs_certificate"] or abs_witness(s)
            if g["abs_certificate"]:return g
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError):pass
    g=high_genus_bound(s) or bound(s)
    if g is None:g=dict(low=0,high=area_bound(f))
    g["abs_certificate"]=abs_witness(s)
    if not g["abs_certificate"]:g['low']=0
    g["high"]=quick_upper(f)
    assert g["low"]<=g["high"],(tag(s),g)
    g["exact"]=g["low"]==g["high"]
    return g
def main():
    save=json.loads(CACHE.read_text()) if CACHE.exists() else {}
    lookup={}
    from four_low_queue import ROOT
    for p in ROOT.glob('*/geometry.json'):
        for k,r in json.loads(p.read_text()).items():
            if 'genus' in r and r['genus'].get('abs_certificate'):lookup[k]=r['genus']
    fs={}
    for p in Path('../regconf/four_mark_batch').glob('*/model.json'):
        m=json.loads(p.read_text())
        for f in forms(m):fs[tag(str(f))]=f
    regconf_keys=set(fs) if '--regconf-only' in sys.argv else None
    for p in ROOT.glob('*/model.json'):
        m=json.loads(p.read_text())
        for key,text in m['forms'].items():
            if key in lookup and not lookup[key]['exact']:fs[key]=fmpq_mpoly(text,R)
    for p in ROOT.glob('*/dkms_model.json'):
        for ident,text in json.loads(p.read_text())['forms'].items():
            path=p.with_name(ident+'.dkms.json')
            if not path.exists():continue
            g=json.loads(path.read_text()).get('genus')
            if g and g.get('abs_certificate') and not g['exact']:
                f=fmpq_mpoly(text.replace('U','k'),R);key=tag(str(f))
                lookup[key]=g;fs[key]=f
    for key,f in sorted(fs.items(),key=lambda z:max(z[1].degrees())):
        if regconf_keys is not None and key not in regconf_keys:continue
        if '--refine' in sys.argv and key in save:
            g=save[key]
            if g['exact'] or g.get('refinement_attempted'):continue
            g['refinement_attempted']=True
            try:
                completed=subprocess.run([sys.executable,'-B',__file__,'--exact'],
                    input=str(f),text=True,stdout=subprocess.PIPE,timeout=25,check=True)
                refined=json.loads(completed.stdout)
                refined['abs_certificate']=refined['abs_certificate'] or g.get('abs_certificate') or abs_witness(str(f))
                if refined['abs_certificate']:
                    lo=max(g['low'],refined['low']);hi=min(g['high'],refined['high'])
                    assert lo<=hi,(key,lo,hi)
                    g.update(low=lo,high=hi,exact=lo==hi,abs_certificate=refined['abs_certificate'],
                             fibres=refined['fibres'])
            except (subprocess.TimeoutExpired,subprocess.CalledProcessError):pass
            tmp=CACHE.with_suffix('.tmp');tmp.write_text(json.dumps(save));tmp.replace(CACHE)
            print('refined',key,f.degrees(),g['low'],g['high'],flush=True)
            continue
        g=save.get(key) or lookup.get(key)
        if key in save and (g['exact'] or g.get('singularity_upper_checked')):continue
        if g is None:g=calculate(str(f))
        elif not g['exact'] and key in lookup:
            g['high']=min(g['high'],quick_upper(f))
            assert g['low']<=g['high']
            g['exact']=g['low']==g['high']
        if not g['exact']:g['singularity_upper_checked']=True
        save[key]=g
        temporary=CACHE.with_suffix('.tmp');temporary.write_text(json.dumps(save));temporary.replace(CACHE)
        print(key,f.degrees(),g['low'],g['high'],flush=True)
if __name__=="__main__":
    if '--exact' in sys.argv:print(json.dumps(get_genus(sys.stdin.read())))
    else:main()
