"""Incidence census for up to three realized marks on seven labels."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import json


V = tuple(range(7))
VSET = frozenset(V)
EDGES = tuple(combinations(V, 2))
BIT = {pair:1 << i for i,pair in enumerate(EDGES)}
ALL = (1 << 21)-1
# Mark syntax: (kind, spare, extra labels) for P/D, (kind, tau, orbits) for F.
# Types P,D,F are the only atoms whose individual rank is >5.
KINDS=('P','D','F','4','5','Z','S')
ORDER={k:i for i,k in enumerate(KINDS)}


def pairings(ls):
    if not ls:
        yield ()
    else:
        a,*other=ls
        for b in other:
            for rest in pairings([q for q in other if q!=b]):
                yield ((a,b),*rest)


def group(k):
    if k=='P':
        return [(k,i,e,M) for i in V for e in combinations(sorted(VSET-{i}),2)
                for M in pairings(sorted(VSET-{i,*e}))]
    if k=='D': return [(k,i,e) for i in V for e in combinations(sorted(VSET-{i}),3)]
    if k=='F': return [(k,i,M) for i in V for M in pairings(sorted(VSET-{i}))]
    if k=='S': return [(k,i) for i in V]
    return [(k,e) for e in combinations(V, {'4':4,'5':5,'Z':2}[k])]


GROUPS={k:group(k) for k in KINDS}
ALL_MARKS=tuple(m for k in KINDS for m in GROUPS[k])
IDS={m:i for i,m in enumerate(ALL_MARKS)}
ALL_PERMS=tuple(permutations(V))


def transform(m,per):
    k,*e=m
    cv=lambda block:tuple(sorted(per[i] for i in block))
    cm=lambda groups:tuple(sorted(cv(pair) for pair in groups))
    if k=='P': return (k,per[e[0]],cv(e[1]),cm(e[2]))
    if k=='D': return (k,per[e[0]],cv(e[1]))
    if k=='F': return (k,per[e[0]],cm(e[1]))
    if k=='S': return (k,per[e[0]])
    return (k,cv(e[0]))


@lru_cache(None)
def permutations_to_seed(m):
    return tuple(perm for perm in ALL_PERMS if transform(m,perm)==GROUPS[m[0]][0])


def canonical(row):
    first=row[0][0]
    return min(tuple(sorted(IDS[transform(m,per)] for m in row))
               for seed in row if seed[0]==first for per in permutations_to_seed(seed))


def bit(a,b):
    return BIT[tuple(sorted((a,b)))]


def mask_edges(block):
    return sum(bit(a,b) for a,b in combinations(block,2))


def add(pivots,vec):
    while vec:
        top=vec.bit_length()-1
        if top not in pivots:
            pivots[top]=vec
            return
        vec^=pivots[top]


@lru_cache(None)
def square_rows(block):
    rows=[]
    if len(block)==4:
        for pq,rs in pairings(block): rows.append(bit(*pq)^bit(*rs))
        rows.extend(mask_edges(trip) for trip in combinations(block,3))
    else:
        for a,b in combinations(block,2):
            others=tuple(i for i in block if i not in (a,b))
            rows.append(bit(a,b)^mask_edges(others))
        rows.extend(mask_edges(quad) for quad in combinations(block,4))
    return rows


@lru_cache(None)
def atom(m):
    k,*e=m
    r4=set();r5=set();rows=[];seed=0
    sorted_union=lambda x,y:tuple(sorted(set(x)|set(y)))
    if k=='4': r4={e[0]}
    if k=='5': r5={e[0]}
    if k=='P':
        spare,ends,matching=e
        board=VSET-{spare,*ends}
        r5={sorted_union(board,[q]) for q in ends}
        r4={sorted_union(pair,ends) for pair in matching}
        seed=mask_edges(sorted(VSET-{spare}))
        rows=[bit(*x) for x in (*matching,ends)]
    if k=='D':
        spare,ext=e
        base=VSET-{spare,*ext}
        r5={sorted_union(base,pair) for pair in combinations(ext,2)}
        seed=mask_edges(sorted(VSET-{spare}))
    if k=='F':
        tau,orbs=e
        seed=sum(bit(tau,x) for pair in orbs for x in pair)
        for (a,b),(c,d) in combinations(orbs,2):
            spokes=bit(tau,a)^bit(tau,c)
            rows.extend((bit(a,c)^bit(b,d)^spokes,bit(a,d)^bit(b,c)^spokes))
        rows.extend(bit(tau,a)^bit(tau,b) for a,b in orbs)
    return r4,r5,rows,seed


def graph5(blocks):
    g=[set() for _ in V]
    for block in blocks:
        i,j=VSET-set(block);g[i].add(j);g[j].add(i)
    return g


def dkms_triples(g):
    for v in V:
        for W in combinations(sorted(g[v]),3):
            yield VSET-{v,*W},frozenset(W),v


def inspect(row):
    zeros=[m[1] for m in row if m[0]=='Z']
    if len(zeros)>1:return 'two zero pairs'
    zero=set(zeros[0]) if zeros else set()
    zbit=bit(*zeros[0]) if zeros else 0
    refl=[m for m in row if m[0]=='F']
    if len(refl)>1:return 'two distinct full rational reflections would rotate 0 to infinity'
    if refl and any(m[0] in ('P','D') for m in row): return 'Q2 reflected Piezas/DKMS'
    if refl and zero:return 'separate normalized zero-reflection chart'
    r4=set();r5=set();rows=[];seed=0;ps=[]
    for mark in row:
        a,b,c,d=atom(mark);r4.update(a);r5.update(b);rows.extend(c);seed|=d
        if mark[0]=='P':ps.append(mark)
    if any(
        mark[0] in ('4','5') and any(
            mark[1] in atom(other)[int(mark[0]) - 4]
            for other in row if other!=mark
        )
        for mark in row
    ):
        return 'explicit regular block is already an induced block'
    if len(r4)>6:return 'more than six R4s'
    if max(Counter(sub for block in r4 for sub in combinations(block,3)).values(),default=0)>2:
        return 'three regular fourths for one triple'
    if any(tuple(sorted(VSET-{spare,*ext})) in r4 for _,spare,ext,_ in ps):
        return 'Piezas regular board gives zero fifth'
    pboards={}
    for _,spare,ext,matching in ps:
        board=VSET-{spare,*ext}
        if zero and zero <= board: return 'Piezas board has zero radicand'
        if board in pboards:return 'two Piezas marks on same board'
        pboards[board]=matching
    g=graph5(r5)
    if any(g[i]&g[j] for i in V for j in g[i]):return 'R5 omission triangle'
    torsion={}
    for base,ext,spare in dkms_triples(g):
        if base in torsion:return 'two order-three orbits on same base'
        torsion[base]=ext
        if any(tuple(sorted(base|{q})) in r4 for q in ext):
            return 'DKMS orbit contains zero'
        if zero <= base|ext and zero & base:return 'DKMS orbit/base zero pair collapse'
    pivots={}
    for mask in rows:
        if not mask&zbit:add(pivots,mask)
    for block in r4|r5:
        for mask in square_rows(block):
            if not mask&zbit:add(pivots,mask)
    rank0=len(pivots)
    mask=seed&~zbit
    while mask:
        b=mask&-mask;add(pivots,b);mask^=b
    C=21-bool(zbit)-len(pivots)
    nominal=7-len(r4-{b for mark in ps for b in atom(mark)[0]})-len(r5)-len(ps)-bool(zbit)-3*len(refl)
    return (nominal,C,21-bool(zbit)-rank0,sorted(r4),sorted(r5))


def run():
    counts=Counter();orbits={}
    for first_kind in KINDS[:3]:
        first=GROUPS[first_kind][0]
        additions=[m for m in ALL_MARKS if ORDER[m[0]]>=ORDER[first_kind] and m!=first]
        for row in ((first,*more) for count in (1,2) for more in combinations(additions,count)):
            out=inspect(row)
            if isinstance(out,str):
                counts[out]+=1
                continue
            nominal,c,c0,_,_=out
            counts['nominal/seeded/raw',len(row),nominal,c,c0]+=1
            if c<=1 and nominal>=1:
                key=canonical(row)
                if key not in orbits:
                    rr=tuple(ALL_MARKS[i] for i in key)
                    orbits[key]=(rr,inspect(rr))
        print('through',first_kind,'available orbits',len(orbits),flush=True)
    with open('superpositions.json','w') as f:
        json.dump([orbits[key] for key in sorted(orbits)],f,indent=1)
    summary=Counter((tuple(r[0] for r in row),info[0],info[1],info[2]) for row,info in orbits.values())
    for k,v in sorted(summary.items()):print('SURVIVOR',k,v)
    for k,v in counts.items():print('RAW',k,v)


if __name__=='__main__':
    run()
