"""Specialize two necessary square conditions at smooth points of each singleton plane."""
from itertools import product
from pathlib import Path
import csv,json
from functools import lru_cache

import numpy as np
from flint import fmpq_mpoly
from sympy import primerange
from four_mark_priority import ROOT,census,ranking,tsv
from four_height import R,powers


def evaluated(f,p):
    d,e=map(int,f.degrees())
    co=np.zeros((d+1,e+1),dtype=np.int64)
    for (i,j),v in f.to_dict().items():co[i,j]=int(v)%p
    return (powers(p,d).T@co%p@powers(p,e))%p


def characters(chart,t,u,p):
    if chart=='P':
        if t in (-1%p,0,1,pow(2,-1,p)) or u in (0,1):return
        m=(t*t-1)*u%p;n=(2*t-1)*pow((t-1)**2*u,-1,p)%p
        if m==n or (2*m+1)%p==0 or (2*n+1)%p==0:return
        a,b=(1+m)%p,(1+n)%p
    elif chart=='S':
        if t in (0,1,p-1,p-2,-pow(2,-1,p)%p):return
        bonds=(u,t*t*u%p,t*t*u*pow(1+t,-2,p)%p)
        if len(set(bonds))<3 or any(v in (0,1) for v in bonds):return
        a,b=u,(bonds[0]-1)*(bonds[1]-1)*pow(bonds[2]-1,-1,p)%p
    else:
        if t in (0,1) or u in (0,1) or t==u:return
        a,b=t,u
    if not a or not b:return
    return int(pow(a,(p-1)//2,p)!=1)+2*int(pow(b,(p-1)//2,p)!=1)


def witnesses(chart,form):
    f=fmpq_mpoly(form.replace('U','k'),R);basis={0};proofs=[]
    fx,fy=(f.derivative(k) for k in ('k','r'))
    for p in primerange(7,150):
        F=evaluated(f,p);dx=evaluated(fx,p);dy=evaluated(fy,p)
        signs={}
        for u,t in zip(*np.nonzero((F==0)&((dx!=0)|(dy!=0)))):
            a,b=int(t),int(u);s=characters(chart,a,b,p)
            if s is not None:signs.setdefault(s,(a,b))
        if not signs:continue
        s0=next(iter(signs))
        for s in signs:
            diff=s^s0
            if diff not in basis:
                proofs.append([p,signs[s0],signs[s],s0,s]);basis|={v^diff for v in basis}
        if len(basis)==4:break
    return len(basis).bit_length()-1,proofs


def main():
    orbits={r['row']:r['representative'] for r in tsv(ROOT/'disproof/four_mark_singleton_orbits.tsv')}
    assert len(orbits)==48
    rows,models,excluded,genera=census();inventory={}
    for entry in tsv(ROOT/'disproof/four_mark_priority.tsv'):
        key=entry['row']
        if key not in orbits:continue
        chart,_,fs=next(m for m in models[key] if m[1]==entry['model'])
        tag=entry['open_factor_ids'];assert tag in fs
        dim,proofs=witnesses(chart,fs[tag])
        inventory[key]=dict(chart=chart,tag=tag,dimension=dim,local_pairs=proofs)
        print(key,chart,dim,flush=True)
    (ROOT/'disproof/four_mark_singleton_covers.json').write_text(json.dumps(inventory,indent=1)+'\n')

if __name__=='__main__':main()

