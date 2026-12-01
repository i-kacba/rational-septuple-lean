"""Remove zero from a reflected quadruple by a rotation at a strong common neighbor."""
from math import gcd
from collections import Counter
import sys
from mw_search import Q,sq,certify,search,emit
def run(H,K):
    pool=set()
    for b in range(2,K+1):
        for a in range(1,b):
            if gcd(a,b)!=1:continue
            f=Q(a,b);v=2*f/(1-f*f);pool.update([v,-v,1/v,-1/v])
    counts=Counter();records=set()
    def check(f,s,k,tau,orbits,classes):
        small=[x for x in pool if x!=tau and sq(1+tau*x)]
        for j,a,b,r in orbits.values():
            if not sq(classes[j]):continue
            p=a*b; core=[Q(0),tau,a,b];D=[tau*(1+r*r)+sgn*2*r/k for sgn in (-1,1)]
            derived=[z for z in D if sq(1+z*z)]+[z/p for z in D];
            for v in set(small+derived):
                if not v or v in core or not sq(1+tau*v) or not sq(1+a*v) or not sq(1+b*v):continue
                assert sq(1+v*v); rot=[(x-v)/(1+v*x) for x in core]; assert not certify(rot);
                orientation=(rot[0]+rot[1])/(1-rot[0]*rot[1]); anchor=(orientation!=0 and orientation not in rot and not certify(rot+[orientation])); key=tuple(sorted(rot));
                if key in records:continue
                records.add(key);counts['quads']+=1;counts['anchor']+=anchor
                if not counts['quads']>8 or anchor:emit('rotated',f=f,v=v,values=rot,axis=orientation,anchor=anchor)
    for b in range(2,H+1):
        for a in range(1,b):
            if gcd(a,b)==1:search(Q(a,b),7,190,0,check)
    emit('rotation-totals',counts=counts,pool=len(pool))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
