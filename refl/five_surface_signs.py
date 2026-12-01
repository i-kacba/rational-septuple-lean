"""Separate surface loci by signs of dependencies among rational edge-product witnesses."""
import json
from fractions import Fraction
from itertools import combinations as choose, permutations
from math import prod
from pathlib import Path
from flint import nmod_mat as Mat
from five_surface_product import gradient,regular

EDGES=list(choose(range(7),2))
def mask(edges):return sum(1<<EDGES.index(tuple(sorted(e))) for e in edges)

def inputs(x,bs):
    for b in bs:
        if len(b)==4:
            for j in b[1:]:
                i=b[0];k,l=sorted(set(b)-{i,j})
                yield mask([(i,j),(k,l)]),x[i]+x[j]-x[k]-x[l]
            for j in b:
                T=[i for i in b if i!=j]; t=[x[i] for i in T]
                yield mask(choose(T,2)),x[j]-sum(t)-2*prod(t)
        else:
            for D in choose(b,2):
                T=sorted(set(b)-set(D));pair=[x[i] for i in D];t=[x[i] for i in T]
                yield mask([*choose(T,2),D]),prod(t)*prod(pair)+2*prod(t)+sum(t)-sum(pair)
            for j in b:
                T=[i for i in b if i!=j]; t=[x[i] for i in T];m=prod(t)
                yield mask(choose(T,2)),(1-m)**2*x[j]-(1+m)*sum(t)-2*sum(prod(z) for z in choose(t,3))

def signature(x,bs,p):
    assert all(regular([x[i] for i in b],1)%p==0 for b in bs)
    q=[(1+x[i]*x[j])%p for i,j in EDGES];assert all(q)
    def rad(mask):return prod(v for i,v in enumerate(q) if mask>>i&1)%p
    base={}; bits=[]
    for m,z in inputs(x,bs):
        w=z*pow(2,-1,p)%p;assert w*w%p==rad(m)
        while m and m.bit_length() in base:
            n,a=base[m.bit_length()];w=w*a*pow(rad(m&n),-1,p)%p;m^=n
        if m:base[m.bit_length()]=(m,w)
        else:
            assert w in (1,p-1);bits.append('+' if w==1 else '-')
    assert len(base)==21
    return ''.join(bits)

def main():
    rows=json.loads(Path('five_surface_rows.json').read_text());mod=json.loads(Path('../regconf/five_mark_surface_modular.json').read_text());weak=json.loads(Path('../regconf/five_mark_surface_boundary.json').read_text())
    other={r['row']:r['x'] for r in map(json.loads,Path('five_surface_weak.jsonl').read_text().splitlines())}
    for key,row in rows.items():
        bs=[v for _,v in row]; blockset={tuple(b) for b in bs}
        perms=[I for I in permutations(range(7)) if {tuple(sorted(I[i] for i in b)) for b in bs}==blockset]
        labels={}; points=[('ordinary',int(p),x) for p,x in mod[key].items()]
        for x in [weak[key]['center']]+([other[key]] if key in other else []):
            x=list(map(Fraction,x));p=next(p for p in (101,103,107,109,113,127) if all(t.denominator%p for t in x) and all((1+a*b).numerator%p for a,b in choose(x,2)))
            points.append(('rational centre',p,[z.numerator*pow(z.denominator,-1,p)%p for z in x]))
        for file in Path('.').glob('five_surface_zero_?.jsonl'):
            for rec in map(json.loads,file.read_text().splitlines()):
                if rec['row']==key and rec['step']=='certificate':points.append(('coordinate zero',rec['p'],rec['point']['x']))
        for mode,p,x in points:
            for I in perms:
                for sign in (-1,1):
                    xx=[sign*x[i]%p for i in I];J=[gradient(xx,b) for b in bs]
                    if Mat(J,p).rank()!=5:continue
                    guards=[[int(i==j) for i in range(7)] for j,z in enumerate(xx) if z==0]+[[int(k==i)-int(k==j) for k in range(7)] for i,j in EDGES if xx[i]==xx[j]]
                    if any(Mat(J+[g],p).rank()!=6 for g in guards):continue
                    tag=signature(xx,bs,p)
                    v=labels.setdefault(tag,{})
                    v.setdefault(mode,dict(p=p,x=xx,perm=I,sign=sign))
        print(json.dumps(dict(row=key,signatures=labels)),flush=True)

if __name__=='__main__':main()
