from exceptional_marks import *
from superpositions import inspect,canonical
from itertools import combinations
import math

def main():
    Bs=GROUPS['4']+GROUPS['5'];C=Counter();A=Counter();o={};rout=[]
    for kind in ('plain','P','D'):
        first=() if kind=='plain' else (GROUPS[kind][0],);n=4-len(first);hist=Counter(); surv=Counter();
        def rec(row,basis,next_,count):
            if count:
                for j in range(next_,len(Bs)-count+1):
                    b=basis.copy()
                    for t in masks(Bs[j]):add(b,t)
                    rec((*row,Bs[j]),b,j+1,count-1)
                return
            c=21-len(basis);hist[c]+=1
            if c>1 or not first:return
            info=inspect(row)
            if isinstance(info,str) or info[0]!=1:return
            if min(cost(sub) for sub in combinations(row,3))<=c:return
            k=canon(row);o[k]=c;surv[c]+=1
        base={}
        for m in first:
            for t in masks(m):add(base,t)
        rec(first,base,0,n);print(kind,'raw',sorted(hist.items()),'consistent incidence filter',sorted(surv.items()),flush=True)
    groups=Counter((ALL_MARKS[k[0]][0],c) for k,c in o.items());print('minimal orbits',groups,flush=True);Path('exceptional_four_rank.json').write_text(json.dumps([[k,c] for k,c in sorted(o.items())]))

if __name__=='__main__':main()
