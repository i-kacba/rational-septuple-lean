"""Ordinary local continuations of rational weak controls with two duplicate/zero slots."""
from exceptional_marks import *
from superpositions_weak import generated_seeds,smooth_guard,regular,graph5,dkms_triples,pieces,degree_three,prod
from superpositions import VSET
def main():
    table={tuple(r['key']):r['C'] for n in ('exceptional_four_local.json','exceptional_multi_local.json') for r in json.loads(Path(n).read_text())};out={};count=Counter();seen=set()
    for name,v in generated_seeds(deep=True):
        v=tuple(v);
        if len(set(v))==7 or len(set(v))<5:continue
        count['seeds']+=1
        cache={};ms=[]
        for b in GROUPS['4']+GROUPS['5']:
            x=tuple(v[i] for i in b[1])
            if x not in cache:cache[x]=regular(x)==0
            if cache[x]:ms.append(b)
        g=graph5([b for k,b in ms if k=='5']);heads=[]
        for base,ext,sp in dkms_triples(g):
            t=[v[i] for i in base]
            if len(set(t))==3 and degree_three(t):heads.append(('D',sp,tuple(sorted(ext))))
        for i,G in enumerate(g):
            for ends in combinations(sorted(G),2):
                if v[ends[0]]==v[ends[1]]:continue
                from superpositions import pairings
                for P in pairings(sorted(VSET-{i,*ends})):
                    if not pieces(v,P) and prod(v[j] for pair in P for j in pair)!=1:heads.append(('P',i,ends,P))
        if not heads:continue
        count['with head']+=1
        for r in combinations(sorted(heads+ms,key=IDS.get),4):
            if r[0][0] not in ('P','D'):continue
            if r not in seen:seen.add(r)
            c=cost(r)
            if c>1 or min(cost(sub) for sub in combinations(r,3))<=c:continue
            k=canon(r)
            if k not in table or k in out:continue
            J=jacobian(v,r)
            if len(J)!=6:continue
            h=smooth_guard(v,r)
            if h:out[k]=[name,tuple(map(IDS.get,r)),list(map(str,v)),h];print('smooth',k,flush=True)
    print(count,'all-place curves',len(out));Path('exceptional_four_weak_local.json').write_text(json.dumps({','.join(map(str,k)):z for k,z in out.items()}))
if __name__=='__main__':main()
