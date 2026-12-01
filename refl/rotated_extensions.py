"""Regular extensions around the nonzero-axis symmetric quartet family."""
import sys
from math import gcd
from itertools import combinations
from collections import Counter
from mw_search import Q,sq,sqrtq,certify,emit
from triangle_extensions import regular,extend
def family(f):
    s=2*f/(1+f*f); k=(1-f*f)/(1+f*f);T=s/k; a=(s-1)*(s*s-4*s-4)/(k*(s-2)**2); b=(s+1)*(s*s+4*s-4)/(k*(s+2)**2);r=4*s/(4-s*s);v=(s*(1+r*r)-2*r)/k; assert sq(1+v*v)
    z=next(y for y in regular([T,a,b,v]) if y);old=[T,a,b,v,z]; assert not certify(old);rot=lambda u:(u-v)/(1+v*u);new=list(map(rot,[0,T,a,b,z])); assert not certify(new);return old,new,(new[0]+new[1])/(1-new[0]*new[1])
def main(H):
    fs=set(); forder=Counter(); best=0
    for m in range(2,H+1):
      for n in range(1,m):
        if gcd(m,n)==1:
            u=Q(2*m*n,m*m-n*n);fs.add(min(u,1/u))
    for f in sorted(fs,key=lambda y:y.denominator):
        try:old,new,t=family(f)
        except (StopIteration,ZeroDivisionError):continue
        for lab,core,axis in [('original',old,old[0]),('rotated',new,t)]:
            res,hits=extend(core,axis);forder[(lab,res[0])]+=1
            if res[0]>best or hits:
                best=max(best,res[0]);gaps=certify(res[1]);assert res[0]==21-len(gaps);emit('record',f=f,mode=lab,score=res[0],values=res[1],gaps=gaps,six=hits)
    emit('totals',fibres=len(fs),counts={str(k):v for k,v in forder.items()})
if __name__=='__main__':main(int(sys.argv[1]))
