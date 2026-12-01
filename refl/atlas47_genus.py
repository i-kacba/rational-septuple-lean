"""Normalize the (20,20) control reductions by closed-point blowups on P1 x P1."""
import json
import sys
from math import comb
from pathlib import Path
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_mpoly_ctx,nmod_mpoly
from five_surface_genus import univar

def field_at(p,h):
    if h is None or h.degree()==1:
        K=fq_default_ctx(p);return K,K(0 if h is None else int(-h[0]/h[1]))
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,h))),check_modulus=False);return K,K.gen()

def higher(K,h):
    if h.degree()==1:return K,-h[0]/h[1],lambda v:v
    p=int(K.characteristic());L=fq_default_ctx(p,K.degree()*h.degree());C=fq_default_poly_ctx(L)
    root=(C([int(v) for v in K.modulus()]).roots()[0][0] if K.degree()>1 else L(0))
    def embed(x):
        res=L.zero()
        for v in reversed(x.to_list()):res=res*root+int(v)
        return res
    return L,C([embed(v) for v in h]).roots()[0][0],embed

def shift(f,k,a):
    if a.is_zero():return f
    F={}
    for (i,j),v in f.items():
        n=(i,j)[k]
        for m in range(n+1):
            ij=(m,j) if k==0 else (i,m);F[ij]=F.get(ij,0)+v*comb(n,m)*a**(n-m)
    return {ij:v for ij,v in F.items() if not v.is_zero()}

def resolve(f,K):
    m=min(i+j for i,j in f);d=m*(m-1)//2
    if m<2:return 0
    C=fq_default_poly_ctx(K);tan=C([f.get((i,m-i),0) for i in range(m+1)])
    if m-tan.degree()>=2:d+=resolve({(j,i+j-m):v for (i,j),v in f.items()},K)
    for h,e in tan.factor()[1]:
        if e<2:continue
        L,a,embed=higher(K,h);F={(i,i+j-m):embed(v) for (i,j),v in f.items()};d+=h.degree()*resolve(shift(F,0,a),L)
    return d

def fibre(poly,h,p,order):
    K,a=field_at(p,h);C=fq_default_poly_ctx(K);n=20
    q={(j,i):K(int(v)) for (i,j),v in poly.to_dict().items()};degree=20
    if h is None:q={(i,degree-j):v for (i,j),v in q.items()};a=K.zero()
    P=C([sum((v*a**j for (i,j),v in q.items() if i==k),K.zero()) for k in range(n+1)])
    if order==2 and P.degree()==n:
        deg=P.gcd(P.derivative()).degree()
        if deg in (1,2):return int(deg==1)
    F=shift(q,1,a);delta=0
    if n-P.degree()>=2:delta+=resolve({(n-i,j):v for (i,j),v in F.items()},K)
    for g,e in P.factor()[1]:
        if e<2:continue
        L,b,embed=higher(K,g);delta+=g.degree()*resolve(shift({ij:embed(v) for ij,v in F.items()},0,b),L)
    return delta

def main(stride):
    data=[json.loads(s) for s in Path('atlas47_plane.jsonl').read_text().splitlines()]
    for r in data[stride::2]:
        p=r['p'];H=nmod_mpoly(r['plane'],nmod_mpoly_ctx.get(('k','l'),p))
        if len(sys.argv)>2:H=H.context().from_dict({(j,i):v for (i,j),v in H.to_dict().items()})
        disc=univar(H.discriminant(1),0,p)
        g=19**2;trace=[]
        for h,e in [*disc.factor()[1],(None,2*19*20-disc.degree())]:
            if e<2:continue
            d=fibre(H,h,p,e);deg=1 if h is None else h.degree();assert 0<=e-2*d<=19;g-=deg*d;trace.append([None if h is None else str(h),e,d])
        assert g>=max(v['genus_lower'] for v in r['genus']);print(json.dumps(dict(id=r['id'],p=p,reduced_genus=int(g),trace=trace),default=int),flush=True)

if __name__=='__main__':main(int(sys.argv[1]))
