from exceptional_marks import *
from superpositions_weak import generated_seeds,smooth_guard
from collections import Counter
def main():
    found={};counts=Counter();mins=Counter()
    for name,VV in generated_seeds():
        if not VV[-1]:continue
        vs=tuple(map(Q,VV));ms=sorted((i for i in seed_marks(vs) if i[0] in ('4','5','P','D')),key=IDS.get);mins['seeds']+=1
        best=21
        for row in combinations(ms,4):
            c=cost(row);best=min(c,best)
            if c>1 or min(cost(ss) for ss in combinations(row,3))<=c:continue
            key=canon(row);prev=found.get(key)
            if prev and prev['smooth']:continue
            smooth=smooth_guard(vs,row);found[key]=dict(key=key,C=c,source=name,vals=list(map(str,vs)),row=list(map(IDS.get,row)),smooth=smooth)
        mins[best]+=1
    print('minima',mins,'reps',len(found),'transverse',Counter(t['C'] for t in found.values() if t['smooth']));Path('exceptional_strong_seeds.json').write_text(json.dumps(list(found.values())))
if __name__=='__main__':main()
