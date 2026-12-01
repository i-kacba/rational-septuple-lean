"""Replay control membership, branch representatives and the reported census totals."""
import json
from fractions import Fraction
from itertools import product
from pathlib import Path
from flint import fmpq as Q
from atlas_busy import controls,EDGES,square
from atlas_busy_covers import build,Poly
from five_surface_search import square_root

def key(xs):
    t=tuple(sorted(map(Fraction,xs)));return min(t,tuple(-v for v in reversed(t)))
def read(name):return list(map(json.loads,Path(name).read_text().splitlines()))

def main():
    proof={s['id']:s for s in read('atlas_busy_covers.jsonl')}; allids={}
    for k,i,_,vs in controls():
        allids[i]=key(vs)
        if k==47:continue
        vals=list(map(lambda x:Q(str(x)),vs));a,b,c,d,e,f,g=vals;z=e if k==26 else f
        rs,norms,fn=build(k,vals);base=[square_root(t(z)) for t in rs];assert all(t is not None and t for t in base)
        def ev(h):return h(z) if isinstance(h,Poly) else h
        ok=False
        for signs in product((-1,1),repeat=4):
            out=fn(z,[t*s for t,s in zip(base,signs)],ev)
            if any(not v for v in out):continue
            if k==26:
                from atlas_busy_covers import fifth
                A=fifth(a,b,c,z)[0];B=fifth(a,b,d,z)[0];target=[A*(1+d*f),B*(1+c*g),A*B*(1+f*g)]
            else:
                from atlas_busy_covers import fifth
                A,N,C=fifth(a,b,c,z);den=(A-a*b*C)**2*A;target=[den*(1+c*g),den*(1+f*g)]
            if out==target:ok=True;break
        assert ok,(i,k)
    seeds=read('atlas_busy_search.jsonl');hits=[(r['id'],key(v)) for r in seeds for v in r['hits']]
    assert all(allids[i]==v for i,v in hits) and {i for i,_ in hits}==set(allids);assert len(seeds)==27
    assert len(set(allids.values()))==27 and len(hits)==33
    boards=sum(row['boards'] for row in seeds)
    assert boards==397143 and all(row['H']==8 for row in seeds)
    for r in seeds:
        for hit in r['hits']:
            x=list(map(Fraction,hit));assert [(i,j) for i,j in EDGES if not square(1+x[i]*x[j])]==[(5,6)]
    gauss=read('atlas_busy_gauss.jsonl');assert len(gauss)==27 and sum(len(r['certificates']) for r in gauss)==651
    for r in gauss:
        for s in r['certificates']:
            a,b,c=s['normal'],s['ds'],s['dt'];d=sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
            assert d%r['p']==s['det']!=0
    planes=read('atlas47_plane.jsonl');gen=read('atlas47_genus.jsonl');other=read('atlas47_genus_other.jsonl')
    assert {r['id']:r['reduced_genus'] for r in gen}=={r['id']:r['reduced_genus'] for r in other}=={r['id']:101 for r in planes}
    assert all(max(r['branch'])==144 for r in planes);assert len(proof)==18
    print(len(allids),'controls;',len(proof),'exact branch models; 651 nonzero Gauss determinants; 9 two-projection genus checks;',boards,'boards;',len(hits),'labelled hits, all known')

if __name__=='__main__':main()
