"""Test whether a simultaneous R4/R5 forces the seventh entry to stay zero near each weak seed."""
from exceptional_marks import *
from superpositions_weak import esym
from math import prod
from superpositions import transform
def pin(row,vals):
    rs=[atom(b) for b in row]
    four=set().union(*(s[0] for s in rs));five=set().union(*(s[1] for s in rs))
    for A in sorted(four):
        if 6 in A or tuple(sorted((*A,6))) not in five:continue
        a=[vals[i] for i in A];N=sum(a)*(1+prod(a))+2*esym(a,3)
        if N:return A
def main():
    out={};summ=Counter();reps={}
    for p in json.loads(Path('exceptional_seed_points.json').read_text()):
        if p['kind']!='boundary' or p['minC']>1:continue
        v=list(map(Q,p['point']));ms=[ALL_MARKS[i] for i in p['marks']]
        for row in combinations(ms,4):
            c=cost(row)
            if c>1 or min(cost(sub) for sub in combinations(row,3))<=c:continue
            k=canon(row);B=pin(row,v);J=jacobian(v,row);rank=0
            for prime in (101,103,107):
                if any(x.denominator%prime==0 for x in v): continue
                M=[[Q(x).numerator*pow(Q(x).denominator,-1,prime)%prime for x in t] for t in J]
                rank=max(rank,rank_mod(prime,M))
            summ[c,bool(B),len(J),rank]+=1
            rep=reps.setdefault(k,{});rep.setdefault((bool(B),len(J),rank),[list(map(IDS.get,row)),p['point'],B])
    print(summ)
    for k,r in sorted(reps.items()):print(k,[(a,b,c) for a,b,c in r])
    Path('exceptional_seed_components.json').write_text(json.dumps([dict(key=k,tests=[dict(pinned=a,neq=b,rank_lower=c,actual=v[0],point=v[1],block=v[2]) for (a,b,c),v in d.items()]) for k,d in sorted(reps.items())]))
if __name__=='__main__':main()
