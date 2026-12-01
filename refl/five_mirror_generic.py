"""Degree-one generic reconstruction from compact mirror planes by full-degree fibres."""
import json
import sys
from itertools import combinations
from flint import fmpz_mpoly as Poly, fmpz_mpoly_ctx as Context, nmod_poly
from five_mirror_components import DIS, REG, plane_factors, rows


def univariate(form,args,p):
    cs=[0]*(int(form.degrees()[-1])+1)
    for ex,v in form.to_dict().items():
        term=int(v)%p
        for a,k in zip(args,ex[:-1]):
            term=term*pow(a,k,p)%p
        cs[ex[-1]]+=term
    return nmod_poly(cs,p)


def unique(forms,args,p):
    polys=[univariate(f,args,p) for f in forms]
    if not any(h and h.degree()==f.degrees()[-1] for h,f in zip(polys,forms)):
        return
    g=polys[0]
    for f in polys[1:]:g=g.gcd(f)
    if g.degree()==1:return -int(g[0])*pow(int(g[1]),-1,p)%p


def smooth(forms,at,p):
    jac=[[int(f.derivative(i)(*at))%p for i in range(len(at))] for f in forms]
    if len(jac)==2:
        a,b=jac
        return any((a[i]*b[j]-b[i]*a[j])%p for i,j in combinations(range(len(at)),2))
    a,b,c=jac
    return any((a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])+a[k]*(b[i]*c[j]-b[j]*c[i]))%p
               for i,j,k in combinations(range(len(at)),3))


def check(key):
    name='_'.join(map(str,key)); d=json.loads((REG/('mirror_'+name+'.json')).read_text())
    fs=plane_factors(key); anchored=key[0]==560
    if anchored:
        ctx=Context.get(('x','y','w')); mid=[]
    else:
        midctx=Context.get((*d['projection'],d['middle_variable']))
        ctx=Context.get((*midctx.names(),d['last_variable']))
        mid=[Poly(s,midctx) for s in d['resultant_of']]
    forms=[Poly(s,ctx) for s in d['remaining']]
    ledger=[c for c in rows(DIS/'mirror_components.tsv') if c['row']==','.join(map(str,key))]
    # The rational factors are eliminated by the exact generic guard check.
    # Include the irreducible norm curve, even though its rational lifts fail.
    wanted={i for i,c in enumerate(ledger,1) if c['status']=='open' or 'imaginary norm' in c['status']}
    result={}
    for p in (13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127):
        for i in sorted(wanted-result.keys()):
            f=fs[i-1]
            for x in range(1,p):
                fx=univariate(f,(x,),p)
                if not fx: continue
                for root,_ in fx.roots():
                    y=int(root)
                    if any(j!=i and int(h(x,y))%p==0 for j,h in enumerate(fs,1)):continue
                    if anchored:
                        w=unique(forms,(x,y),p)
                        if w is None:continue
                        U,V,W=x,y*y%p,w
                        L=x*(1+2*y-y*y-x)%p; at=(x,y,w)
                    else:
                        v=unique(mid,(x,y),p)
                        if v is None:continue
                        w=unique(forms,(x,y,v),p)
                        if w is None:continue
                        sol=dict(zip(ctx.names(),(x,y,v,w)))
                        L,U,V,W=[sol[k] for k in ('L','u','v','w')]; at=(x,y,v,w)
                    if 0 in (L,1-L,U,V,W) or not all(int(h(*at))%p==0 for h in forms):continue
                    us=[1,*[z for a in (U,V,W) for z in (a,L*pow(a,-1,p)%p)]]
                    if len(set(us))!=7 or L in us or not all((L*(1-L)+(a-L)*(b-L))%p for a,b in combinations(us,2)):continue
                    if not smooth(forms,at,p):continue
                    result[i]=dict(prime=p,point=at)
                    break
                if i in result:break
        if wanted==result.keys():break
    print(json.dumps(dict(key=key,witnesses=result,missing=sorted(wanted-result.keys()))),flush=True)
    assert wanted==result.keys()


if __name__=='__main__':
    for k in sys.argv[1:]:check(tuple(map(int,k.split(','))))
