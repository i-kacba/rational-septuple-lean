"""Find rational weak points with a smooth ordinary deformation at all places."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import isqrt, prod
from pathlib import Path
import re
import json

from superpositions import (V,VSET,GROUPS,group,IDS,atom,graph5,canonical,dkms_triples,inspect,ORDER)
from six_block_modular import rank_mod


def square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator


def esym(x,i):
    return sum(prod(c) for c in combinations(x,i))


def regular(vals):
    left=sum(vals)-(prod(vals) if len(vals)==5 else 0)
    return left*left-4*(1+esym(vals,2)+esym(vals,4))


def pieces(vals,pairs):
    u,v=(prod(vals[i] for i in pair) for pair in pairs)
    return (u*v-1)**2-4*(1+u)*(1+v)


def degree_three(vals):
    x,y,z=vals; P=x*y*z;A=x*y+x*z+y*z;B=P*(x+y+z)
    f=1+A+B+P*P
    return f!=0 and (3+2*A+B)**2==4*(3+A)*f


def seed_marks(vals):
    blocks={k:[m for m in GROUPS[k] if regular([vals[i] for i in m[1]])==0] for k in ('4','5')}
    g=graph5([m[1] for m in blocks['5']])
    d=[('D',v,tuple(sorted(ext))) for base,ext,v in dkms_triples(g)
       if len({vals[i] for i in base})==3 and degree_three([vals[i] for i in base])]
    pcs=[]
    for mark in GROUPS['P']:
        _,spare,ends,matching=mark
        if set(ends)<=g[spare] and pieces(vals,matching)==0:
            pcs.append(mark)
    zs=[m for m in GROUPS['Z'] if vals[m[1][0]]*vals[m[1][1]]==-1]
    strong=[m for m in GROUPS['S'] if square(1+vals[m[1]]**2)]
    ff=[m for m in GROUPS['F'] if vals[m[1]]!=0 and ('S',m[1]) in strong
        and all((1+vals[m[1]]*vals[a])*vals[b]==vals[m[1]]-vals[a] for a,b in m[2])]
    return (*pcs,*d,*ff,*blocks['4'],*blocks['5'],*zs,*strong)


def grad_regular(vals, block):
    xx=[vals[i] for i in block]
    linear=sum(xx)-(prod(xx) if len(block)==5 else 0)
    result=[0]*7
    for i in block:
        rr=[vals[j] for j in block if j!=i]
        result[i]=2*linear*(1-(prod(rr) if len(block)==5 else 0))-4*(sum(rr)+esym(rr,3))
    return result


def grad_piezas(vals, pairs):
    (a,b),(c,d)=pairs
    u,v=vals[a]*vals[b],vals[c]*vals[d]
    X=2*(u*v-1)*v-4*(1+v)
    Y=2*(u*v-1)*u-4*(1+u)
    out=[0]*7
    out[a]=X*vals[b];out[b]=X*vals[a];out[c]=Y*vals[d];out[d]=Y*vals[c]
    return out


def grad_zero(vals, pair):
    out=[0]*7;a,b=pair;out[a]=vals[b];out[b]=vals[a];return out


def jacobian(vals, row):
    r4=set();r5=set();derived=set();other=[]
    for mark in row:
        a,b,_,_=atom(mark);r4|=a;r5|=b
        if mark[0]=='P':
            derived|=a;other.append(grad_piezas(vals,mark[3]))
        if mark[0]=='Z':
            other.append(grad_zero(vals,mark[1]))
        if mark[0]=='F':
            _,t,orbits=mark
            for a,b in orbits:
                z=[0]*7;z[t]=vals[a]*vals[b]-1;z[a]=vals[t]*vals[b]+1;z[b]=1+vals[t]*vals[a]
                other.append(z)
    return [*(grad_regular(vals,b) for b in sorted((r4-derived)|r5)),*other]


def smooth_guard(vals,row):
    guard=[]
    for i,x in enumerate(vals):
        if x==0: guard.append([int(j==i) for j in V])
    for a,b in combinations(V,2):
        if vals[a]==vals[b]:guard.append([int(j==a)-int(j==b) for j in V])
    assert guard
    J=jacobian(vals,row)
    need=len(J)
    for p in (101,103,107,109,127,131,137):
        if any(x.denominator%p==0 for x in vals):continue
        reduce=lambda r:[Q(x).numerator*pow(Q(x).denominator,-1,p)%p for x in r]
        JJ=[reduce(r) for r in J]
        if rank_mod(p,JJ)==need and all(rank_mod(p,JJ+[g])==need+1 for g in guard):
            return p,need
    return None


def catalog():
    path=Path(__file__).resolve().parents[1]/'lit'/'rathbun_2001_sextuples.txt'
    for line in path.read_text().splitlines():
        vals=re.match(r'^\((\d+)\)\s+\[([^\]]+)\]',line)
        if vals:
            idx,items=vals.groups()
            yield idx,tuple(Q(x) for x in items.split(','))
    yield 'rStation 75',tuple(map(Q,'4820/6713 -6713/4820 -12404587884/9588301885 3431235/6471332 283285860/1002165649 -9747036/8089165'.split()))


def generated_seeds(deep=False):
    seen=set()
    for name,core in catalog():
        if not deep:
            for extra in (Q(0),*(x for x in core if square(1+x*x))):
                yield name,(*core,extra)
            continue
        for quint in combinations(core,5):
            for extra in combinations_with_replacement((Q(0),*(x for x in quint if square(1+x*x))),2):
                vals=tuple(sorted((*quint,*extra)))
                if vals not in seen:
                    seen.add(vals)
                    yield name,vals


def main():
    import sys
    deep='--deep' in sys.argv[1:]
    ledger=json.load(open('superpositions.json'))
    def tup(obj):return tuple(map(tup,obj)) if isinstance(obj,list) else obj
    allowed={tuple(IDS[m] for m in tup(row)):info for row,info in ledger}
    found={};potential=set();atlas=[];weak_count=0
    for name,vals in generated_seeds(deep):
        weak_count+=1
        if any(1+x*y==0 for x,y in combinations(vals,2)):
            continue
        marks=seed_marks(vals)
        if not any(m[0] in ('P','D','F') for m in marks):continue
        for n in (2,3):
            for row in combinations(marks,n):
                if row[0][0] not in ('P','D','F'):continue
                row=tuple(sorted(row,key=lambda m:IDS[m]))
                out=inspect(row)
                if isinstance(out,str) or out[0]<1 or out[1]>1:continue
                key=canonical(row)
                if key not in allowed:continue
                potential.add(key)
                if key in found:continue
                proof=smooth_guard(vals,row)
                if proof is None:continue
                assert all(square(1+x*y) for x,y in combinations(vals,2))
                found[key]=(name,*proof)
                row_data=(key,row,allowed[key][:3],name,*proof,[str(x) for x in vals])
                atlas.append(row_data)
                print('LOCAL',*row_data,flush=True)
    print('SUMMARY weak seeds',weak_count,'matched orbits',len(potential),'certified',len(found),flush=True)
    with open('superpositions_deep.json' if deep else 'superpositions_weak.json','w') as handle:
        json.dump(atlas,handle,indent=1)


if __name__=='__main__':
    main()
