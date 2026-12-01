"""Profile a nonsplit square condition from a fixed singleton row and screen its Prym."""
import sys
import json
from four_mark_singleton_squares import ROOT,D,R,k,r,fmpz_mpoly,tsv
from four_factored_resultant import irreducible_factors
from mirror_genus import Projection
from cypari2 import Pari
from four_mark_factors import toric_factors,integral,subset_sums
from sympy import primerange
def doit(key,num):
    entry=next(q for q in tsv(D/'four_mark_priority.tsv') if q['row']==key)
    a=json.loads((ROOT/entry['model']).read_text())
    if 'forms' in a:form=a['forms'][entry['open_factor_ids']]
    elif key in a:
        from four_height import tag
        form=next(s for _,s in a[key]['factors'] if tag(s)==entry['open_factor_ids'])
    else:
        from four_pool_genus import forms
        from four_height import tag
        form=next(str(f) for f in forms(a) if tag(str(f))==entry['open_factor_ids'])
    f=fmpz_mpoly(form.replace('U','k'),R);d=int(f.degrees()[0])
    chart=json.loads((D/'four_mark_singleton_squares.json').read_text())[key]['chart']
    if chart=='P':
        n,h=(k-1,r*r-1) if num==0 else (2*r-1,(r-1)**2*(k-1))
    else:n,h=k,1
    co=[R.constant(0) for _ in range(d+1)]
    for (i,j),c in f.to_dict().items():co[i]+=c*r**j
    g=sum(c*n**i*h**(d-i) for i,c in enumerate(co));[g]=[w for w,_ in irreducible_factors(g) if w.degrees()[0]]
    p=Pari();p.default('nbthreads',1);p.allocatemem(128<<20,1024<<20,silent=True)
    pk,pr=p('k'),p('r');gg=p(str(g));obj=Projection(p,gg,pk,pr)
    profiles=[obj.profile(t) for t in (0,None)];odd=sum(n for v in profiles for e,n in v.items() if e%2)
    genus=entry['known_genera'];print(key,num,genus,odd,profiles,flush=True)
    if not genus.isdecimal():return
    genus=int(genus);dim=genus-1+odd//2;assert odd%2==0
    lift=gg.subst(pk,pk**2);ds=set(range(1,5));record=[]
    for prime in (map(int,sys.argv[3:]) if len(sys.argv)>3 else primerange(5,114)):
        if not (integral(p,gg,pk,pr,prime) or integral(p,gg,pr,pk,prime)):continue
        if not (integral(p,lift,pk,pr,prime) or integral(p,lift,pr,pk,prime)):continue
        roots=[]
        ls=toric_factors(p,gg,pk,pr,prime,square_cover_prym=True,linear_roots=roots)
        if sum(ls)!=dim:continue
        base=toric_factors(p,gg,pk,pr,prime)
        if sum(base)!=genus:continue
        print('ordinary factors',prime,'base',base,'Prym',ls,flush=True)
        allowed=ds.intersection(subset_sums(ls))
        if roots:print('roots',prime,roots,flush=True)
        if all(min(a,prime-a)**2>4*prime for a in roots):allowed.discard(1)
        if allowed!=ds:record.append([prime,ls]);ds=allowed;print('Prym',key,num,dim,record,sorted(ds),flush=True)
        if not ds:break
if __name__=='__main__':doit(sys.argv[1],int(sys.argv[2]))

