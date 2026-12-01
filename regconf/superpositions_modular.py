"""Odd-prime smooth lifts for marked superpositions via finite rooted cliques."""
from argparse import ArgumentParser
from array import array
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import prod

from superpositions import V,VSET,GROUPS,IDS,graph5,dkms_triples,inspect,canonical
from superpositions_weak import regular,pieces,degree_three,jacobian
from six_block_modular import rank_mod


PRIMARY={'P','D','F'}


def cliques(p):
    squares={r*r%p for r in range(p)}
    joined=[sum(1<<j for j in range(1,p) if j!=i and (1+i*j)%p in squares) for i in range(p)]
    def go(mask,what):
        if len(what)==7:
            if what<=tuple(p-i for i in what[::-1]):yield what
        else:
            k=7-len(what)
            while mask.bit_count()>=k:
                pick=mask&-mask;mask^=pick
                i=pick.bit_length()-1
                yield from go(mask&joined[i],(*what,i))
    yield from go((1<<p)-2,())


def datum(p,x):
    r5=[m for m in GROUPS['5'] if regular([x[i] for i in m[1]])%p==0]
    g=graph5([m[1] for m in r5])
    D=[('D',c,tuple(sorted(e))) for b,e,c in dkms_triples(g)]
    may_P=any(len(adj)>1 for adj in g)
    PP=[m for m in GROUPS['P'] if set(m[2])<=g[m[1]] and pieces(x,m[3])%p==0] if may_P else []
    F=[]
    sq={r*r%p for r in range(1,(p+1)//2)}
    flags=[('S',i) for i in V if (1+x[i]*x[i])%p in sq]
    for _,tau in flags:
        pairs=[]
        unused=sorted(set(VSET)-{tau})
        while unused:
            i=unused.pop(0);d=(1+x[tau]*x[i])%p
            if not d:break
            yi=(x[tau]-x[i])*pow(d,-1,p)%p
            try:j=x.index(yi)
            except ValueError:break
            if j not in unused:break
            unused.remove(j);pairs.append((i,j))
        if len(pairs)==3:F.append(('F',tau,tuple(pairs)))
    if not any((PP,D,F)):return (),()
    zs=[m for m in GROUPS['Z'] if (1+x[m[1][0]]*x[m[1][1]])%p==0]
    if len(zs)>1:return (),()
    r4=[m for m in GROUPS['4'] if regular([x[i] for i in m[1]])%p==0]
    return (PP+D+F+r4+r5+zs+flags),zs


@lru_cache(None)
def qualifying(row):
    measure=inspect(row)
    if isinstance(measure,str) or measure[0]<1 or measure[1]>1:return None
    return canonical(row)


def main(primes):
    def nested(a):return tuple(map(nested,a)) if isinstance(a,list) else a
    ledger=json.load(open('superpositions.json'))
    allowed={tuple(IDS[m] for m in nested(row)):info for row,info in ledger}
    out={};unique=set()
    for p in primes:
        examined=0;marks_nb=0;counts=0
        for vals in cliques(p):
            examined+=1
            marks,zs=datum(p,vals)
            if not marks:continue
            marks_nb+=1
            for n in (2,3):
                for row in combinations(marks,n):
                    if row[0][0] not in PRIMARY:continue
                    if bool(zs)!=any(m[0]=='Z' for m in row):continue
                    row=tuple(sorted(row,key=lambda m:IDS[m]))
                    k=qualifying(row)
                    if k not in allowed or (p,k) in out:continue
                    J=jacobian(vals,row)
                    if rank_mod(p,J)!=len(J):continue
                    out[p,k]=row,vals
                    unique.add(k); counts+=1
        print(p,'examined ordinary cliques',examined,'with mechanism',marks_nb,'lifts',counts,'union',len(unique),flush=True)
    cross=Counter((allowed[k][0],allowed[k][1],allowed[k][2]) for k in unique)
    print('distribution',dict(cross),flush=True)
    with open('superpositions_modular.json','w') as f:
        json.dump([(p,k,row,vals) for (p,k),(row,vals) in sorted(out.items())],f,indent=1)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('primes',nargs='*',type=int,default=[43,53,59,67,79,89,97,101,109,113,127])
    main(parser.parse_args().primes)
