"""Canonical incidence census of one mirror and three ordinary R4/R5 marks."""
import json
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from exceptional_marks import GROUPS,ALL_MARKS,IDS,atom,bit,add,masks,Path
from superpositions import square_rows,transform
from superpositions_weak import jacobian
from six_block_modular import rank_mod
from fractions import Fraction as Q

F=GROUPS['F'][0];BLOCKS=GROUPS['4']+GROUPS['5'];U=tuple(range(7))
G=[(0,*[j for i,flip in zip(p,f) for j in F[2][i][::flip]]) for p in permutations(range(3)) for f in product((1,-1),repeat=3)]
PER=[{IDS[b]:IDS[transform(b,g)] for b in BLOCKS} for g in G]
def orbit(row): return {tuple(sorted(p[j] for j in row)) for p in PER}
def forces(row):
    return sorted(set(row)|{IDS[('5',tuple(sorted((0,*block,*rest))))] for i in row if ALL_MARKS[i][0]=='5' for b in [set(ALL_MARKS[i][1])] if 0 in b for block in F[2] if set(block)<=b and len(b&set(block))==2 for rest in [tuple(next(v for v in pair if v not in b) for pair in F[2] if pair!=block and len(b&set(pair))==1)] if len(rest)==2})

def mat_cost(row,pre):
    p={}
    for m in atom(F)[2]:add(p,m)
    if pre:
        for a,b in F[2]:add(p,bit(0,a))
    for idx in row:
        for m in masks(ALL_MARKS[idx]):add(p,m)
    return 21-len(p)

def dead(row):
    rs=[set(ALL_MARKS[i][1]) for i in row];eds=[set(U)-s for s in rs if len(s)==5]
    if any(sum(i in e for e in eds)>=3 for i in U):return 'DKMS'
    if any(sum(i in e for e in eds)==2 for i in U) and any(len(set.union(*q))==4 and all(sum(i in e for e in q)==2 for i in set.union(*q)) for q in combinations(eds,4)):return 'R5 4-cycle'
    if any(all(set(pair)<=s or set(pair).isdisjoint(s) for pair in F[2]) and 0 not in s for s in rs):
        doubles=[s for s in rs if len(s)==4 and 0 not in s and all(set(pair)<=s or set(pair).isdisjoint(s) for pair in F[2])]
        if len(doubles)==3:return 'three paired R4'
    return None

def census():
    seen=set();rows=[];by_key={}
    for combo in combinations([IDS[b] for b in BLOCKS],3):
        if combo in seen:continue
        o=orbit(combo);key=min(o);seen.update(o);full=forces(key);cu=mat_cost(full,False);cs=mat_cost(full,True);d=dead(full);i=len(rows)
        rows.append(dict(key=key,implied=full,Cinc=cu,Croot=cs,excluded=d,primes={}))
        for members in o:by_key[members]=i
    return rows,by_key

if __name__=='__main__':
    rows,lookup=census();print('orbits',len(rows));print('cost pairs',sorted(Counter((r['Cinc'],r['Croot']) for r in rows).items()));print('dyadic',Counter(r['excluded'] for r in rows if r['Cinc']==0));
    Path('exceptional_reflection_rows.json').write_text(json.dumps(rows));Path('exceptional_reflection_lookup.json').write_text(json.dumps([[*k,v] for k,v in lookup.items()]))
