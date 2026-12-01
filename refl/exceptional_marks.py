"""Four actual marks at rational seeds, and exact incidence rank without pre-rooting edges."""
import json,sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as Q
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'regconf'))
from superpositions import IDS, ALL_MARKS, GROUPS, atom, bit, square_rows, add, canonical, V
from superpositions_weak import seed_marks,jacobian
from six_block_modular import rank_mod

@lru_cache(None)
def masks(mark):
    r4,r5,rows,_=atom(mark)
    # Only directly certified blocks for a P mark. Its induced R4s are redundant here.
    if mark[0]=='P':r4=set()
    return tuple(rows)+tuple(row for b in sorted(r4|r5) for row in square_rows(b))

@lru_cache(None)
def cost(row):
    basis={}
    for mk in row:
        for m in masks(mk):add(basis,m)
    return 21-len(basis)

def transversality(vals,row):
    J=jacobian(vals,row); n=len(J)
    if n>=7:return None
    tail=[0]*6+[1]
    for p in (101,103,107,109,113,127,131):
        if any(x.denominator%p==0 for x in vals):continue
        reduce=lambda rr:[Q(x).numerator*pow(Q(x).denominator,-1,p)%p for x in rr]
        M=list(map(reduce,J))
        if rank_mod(p,M)==n and rank_mod(p,M+[tail])==n+1:return [7-n,p]
    return None

@lru_cache(None)
def canon(row):return canonical(row)

def main():
    root=Path(__file__).resolve().parent.parent
    rows=json.loads((root/'boundary_seeds.json').read_text());boundary={tuple(i['S']) for i in rows}
    near=json.loads((root/'nearfam/census.json').read_text())
    points=[('boundary',tuple(map(Q,i))+(Q(0),)) for i in sorted(boundary)]+[('near',tuple(map(Q,i['entries']))) for i in near if len(i['failures'])==1]
    counts=Counter();result={};per_seed=[]
    for q,(kind,vals) in enumerate(points):
        marks=tuple(sorted((m for m in seed_marks(vals) if m[0] in ('4','5','P','D')),key=IDS.get))
        ranks=Counter(); best=21
        for row in combinations(marks,4):
            c=cost(row);best=min(best,c);ranks[c]+=1
            if c>1:continue
            # Skip any earlier triple that already has this cost.
            if min(cost(sub) for sub in combinations(row,3))<=c:continue
            key=canon(row); k=(kind,key)
            old=result.get(k)
            if old and (old['smooth'] or kind=='near'):continue
            smooth=transversality(vals,row) if kind=='boundary' else None
            result[k]=dict(kind=kind,ids=key,actual=tuple(map(IDS.get,row)),C=c,point=list(map(str,vals)),smooth=smooth)
        counts[kind,best]+=1;per_seed.append(dict(kind=kind,point=list(map(str,vals)),marks=list(map(IDS.get,marks)),minC=best,ranks=dict(ranks)))
        if q%100==0:print('seed',q,'rows',len(result),flush=True)
    print('minimum costs',dict(counts),'new representatives',len(result),flush=True)
    print('new smooth',Counter((x['C'],x['smooth'][0]) for x in result.values() if x['smooth']),flush=True)
    Path('exceptional_seed_rows.json').write_text(json.dumps(list(result.values()),indent=1))
    Path('exceptional_seed_points.json').write_text(json.dumps(per_seed))

if __name__=='__main__':main()
