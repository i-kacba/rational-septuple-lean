"""Exact projective sieve on the Piezas parameter r. Each primitive factor is sieved separately."""
import argparse
import hashlib
import json
import subprocess
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from math import gcd,isqrt
import numpy as np
from flint import fmpq_mpoly,fmpq_mpoly_ctx, fmpq_poly
from sympy import primerange

R=fmpq_mpoly_ctx.get(('k','r'))
# Each excluded factor has a stated ordinary guard in the report.
EXCLUDED={'k','k - 1','r','r - 1','r + 1','2*r - 1',
          'k*r^2 - k + 1','k*r^2 - 2*k*r + k + 2*r - 1',
          'k*r^4 - 2*k*r^3 + 2*k*r - k - 2*r + 1','2*k*r^2 - 2*k + 1'}
def load_rows():
    rows={}
    for i in [0,1,2]:rows.update(json.loads(Path(f'four_plane_None_{i}.json').read_text()))
    return rows
def tag(s):return hashlib.sha256(s.encode()).hexdigest()[:16]
def searchable_forms():
    from four_low_queue import ledger_exclusions
    forms={}
    for key,row in load_rows().items():
        skipped=ledger_exclusions(key)
        for degree,s in row['factors']:
            if s not in EXCLUDED and tag(s) not in skipped:forms[s]=tuple(degree)
    return forms
def root(q):
    if q<0:return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    if a*a==q.numerator and b*b==q.denominator:return Fraction(a,b)
def ratroots(f):
    if not f:raise ValueError("unrestricted fibre")
    return [Fraction(int(-v[0].numerator),int(v[0].denominator))/Fraction(int(v[1].numerator),int(v[1].denominator)) for v,e in f.factor()[1] if v.degree()==1]
@lru_cache(maxsize=256)
def powers(p,d):
    t=np.arange(p,dtype=np.int64);V=[np.ones(p,dtype=np.int64)]
    for _ in range(d):V.append(V[-1]*t%p)
    return np.array(V)
def masks(f,p):
    dk,dr=map(int,f.degrees());M=np.zeros((dr+1,dk+1),dtype=np.int64)
    for (i,j),c in f.to_dict().items():M[j,i]=int(c)%p
    K,T=powers(p,dk),powers(p,dr);coeff=(T.T@M)%p
    r=np.arange(p,dtype=np.int64)[:,None];k=np.arange(p,dtype=np.int64)[None,:]
    sq=np.zeros(p,dtype=bool);sq[(k*k%p).ravel()]=True
    good=((coeff@K)%p==0)&sq[(1+(r*r-1)*k)%p]&sq[(k*(k*(r-1)**2+2*r-1))%p]
    inf=bool(M[-1,-1]==0 or np.any((M[-1]@K)%p==0))
    allowed=list(np.any(good,axis=1)|(coeff[:,-1]==0))+[inf]
    if p<=7:
        terms=[(i,j,int(c)) for (i,j),c in f.to_dict().items()]
        sqs={v*v%p for v in range(p)}
        for a in range(p+1):
            yes=False
            for b in range(p+1):
                val=sum(c*(int(i==dk) if b==p else pow(b,i,p))*(int(j==dr) if a==p else pow(a,j,p)) for i,j,c in terms)
                if val%p==0 and (a==p or b==p or ((1+(a*a-1)*b)%p in sqs and b*(b*(a-1)**2+2*a-1)%p in sqs)):yes=True
            assert bool(allowed[a])==yes
    return ''.join('1' if t else '0' for t in allowed)
def area_bound(f):
    pts=sorted(f.to_dict())
    def half(ps):
        h=[]
        for x,y in ps:
            while len(h)>1:
                a,b=h[-2];c,d=h[-1]
                if (c-a)*(y-b)-(d-b)*(x-a)>0:break
                h.pop()
            h.append((x,y))
        return h
    hull=half(pts)[:-1]+half(pts[::-1])[:-1]
    area2=sum(a*d-b*c for (a,b),(c,d) in zip(hull,hull[1:]+hull[:1]))
    boundary=sum(gcd(c-a,d-b) for (a,b),(c,d) in zip(hull,hull[1:]+hull[:1]))
    return max(0,(area2-boundary)//2+1)
def go(s,H,last,path):
    f=fmpq_mpoly(s,R);deg=list(map(int,f.degrees()));masksfile=path/(tag(s)+'.mask')
    masksfile.write_text(''.join(f'{p} {masks(f,p)}\n' for p in primerange(3,last+1)))
    data=subprocess.run(['../regconf/projection_sieve',str(H),str(H),str(masksfile),'all'],check=True,capture_output=True,text=True)
    return factor_fibres(f,H,last,data.stdout)
def factor_fibres(f,H,last,fractions):
    deg=list(map(int,f.degrees()));stats=Counter();pairs=[];vertical=[]
    inputs=[tuple(map(int,line.split())) for line in fractions.splitlines()]
    if inputs:stats['projective survivors']=len(inputs)
    if len(inputs)>200:
        # A rational affine root has a projective reduction at every prime.
        # This second pass uses only the plane equation, preserving the
        # counts of affine roots even when they fail the later square tests.
        ns,ds=np.asarray(inputs,dtype=np.int64).T
        for p in primerange(257,522):
            if len(ns)<128:break
            M=np.zeros((deg[0]+1,deg[1]+1),dtype=np.int64)
            for ij,c in f.to_dict().items():M[ij]=int(c)%p
            coeff=powers(p,deg[1]).T@M.T%p
            all_r=np.r_[np.any((coeff@powers(p,deg[0]))%p==0,axis=1)|(coeff[:,-1]==0), M[-1,-1]%p==0 or np.any(M[:,-1]@powers(p,deg[0])%p==0)]
            inv=np.array([0,*[pow(v,-1,p) for v in range(1,p)]])
            q=ds%p
            ok=all_r[np.where(q,(ns%p)*inv[q]%p,p)]
            ns=ns[ok];ds=ds[ok]
        inputs=zip(map(int,ns),map(int,ds))
    cf=[(i,j,int(c)) for (i,j),c in f.to_dict().items()]
    for a,b in inputs:
        r=Fraction(a,b)
        if r in (-1,0,1,Fraction(1,2)):continue
        co=[0]*(deg[0]+1)
        powers_r=[a**j*b**(deg[1]-j) for j in range(deg[1]+1)]
        for i,j,c in cf:co[i]+=c*powers_r[j]
        g=fmpq_poly(co)
        if not g:vertical.append(str(r));continue
        for k in ratroots(g):
            stats['affine pairs']+=1
            if k in (0,1):continue
            p=r*r-1;q=(2*r-1)/(r-1)**2
            if p*k==q or not root(1+p*k) or not root(1+q/k):continue
            pairs.append([str(r),str(k)])
    return dict(height=H,prime_bound=last,degree=deg,interior=int(area_bound(f)),stats=dict(stats),pairs=pairs,vertical=vertical)
def main():
    arg=argparse.ArgumentParser();arg.add_argument('--height',type=int,default=100000);arg.add_argument('--factor');arg.add_argument('--last',type=int,default=251);arg.add_argument('--shards',type=int,default=1);arg.add_argument('--shard',type=int,default=0);a=arg.parse_args()
    base=Path('four_sieve' if (a.height,a.last)==(100000,251) else f'four_sieve_{a.height}_{a.last}');base.mkdir(exist_ok=True)
    fs=searchable_forms()
    for s in sorted(fs,key=lambda t:(fs[t],t)):
        key=tag(s);dest=base/(key+'.json')
        if (a.factor and key!=a.factor) or int(key,16)%a.shards!=a.shard:continue
        if dest.exists():
            cached=json.loads(dest.read_text());assert (cached['height'],cached['prime_bound'])==(a.height,a.last);continue
        result=go(s,a.height,a.last,base);dest.write_text(json.dumps(result));print(key,fs[s],result,flush=True)
if __name__=='__main__':main()
