"""Search absolute and control-centred boxes on the two anchored conics. Every hit gets all 21 tests."""
import json
import sys
import subprocess
from fractions import Fraction
from itertools import combinations
from math import gcd,isqrt
from atlas_busy import controls,EDGES,regular
from five_surface_search import Q,square_root,next_entries

def slope(a,b,x):
    s=square_root(1+a*x);t=square_root(1+b*x)
    assert s is not None and t is not None
    return (t-1)/(s-1)

def conic(a,b,k):
    den=a*k*k-b
    if not den:return
    s=(a*k*k-2*a*k+b)/den;t=1+k*(s-1);return (s*s-1)/a,s,t

def main(H):
    grid={Q(n,d) for d in range(1,H+1) for n in range(-H,H+1) if gcd(n,d)==1}
    for kind,idx,bs,data in controls():
        xs=[Q(str(t)) for t in data];a,b,c0,d0,e0,f0,g0=xs;r=square_root(1+a*b)
        k0=slope(a,b,c0);z0={26:e0,47:d0,52:f0}[kind];l0=slope(a,b,z0)
        boards=set();hits=set();counts=[0,0,0];tested=0
        def rooted(x,y):
            t=1+x*y;return bool(t) and square_root(t) is not None
        def record(x):
            if len(set(x))!=7 or not all(x):return
            if any(regular([x[t] for t in bb]) for bb in bs):return
            bad=[(i,j) for i,j in EDGES if not rooted(x[i],x[j])]
            if bad not in ([(5,6)],[]):return
            hit=tuple(map(str,x));hits.add(hit)
            if not bad:
                assert all(1+x[i]*x[j]>0 for i,j in EDGES);print('SEPTUPLE',hit,flush=True)
                subprocess.run([sys.executable,'../lean/make_submission.py',*hit,'--out','AtlasSubmission.lean'],check=True)
        for shift in (False,True):
            cs={};zs={}
            for k in grid:
                res=conic(a,b,k+(k0 if shift else 0))
                if res and res[0] and res[0] not in (a,b):cs[res[0]]=res[1:]
                res=conic(a,b,k+(l0 if shift else 0))
                if res and res[0] and res[0] not in (a,b):zs[res[0]]=res[1:]
            for c,(s,t) in cs.items():
                for z in zs:
                    if c==z or (c,z) in boards:continue
                    boards.add((c,z));tested+=1
                    if not rooted(c,z):continue
                    counts[0]+=1
                    def fifth(board):return next_entries(tuple(sorted(board)))
                    if kind==52:
                        f=z;de=fifth((a,b,c,f))
                        if len(de)!=2 or not rooted(*de):continue
                        counts[1]+=1
                        for d,e in (de,de[::-1]):
                            if len({a,b,c,d,e,f})!=6 or not d or not e:continue
                            for g in fifth((a,b,d,e)):record((a,b,c,d,e,f,g))
                    else:
                        for mate in (a+b+c+2*a*b*c+2*r*s*t,a+b+c+2*a*b*c-2*r*s*t):
                            if not mate or mate in (a,b,c,z) or not rooted(z,mate):continue
                            counts[1]+=1
                            if kind==26:
                                d,e=mate,z; fs=fifth((a,b,c,e));gs=fifth((a,b,d,e))
                            else:
                                f,d=mate,z; fs=fifth((a,b,d,f));gs=fifth((a,b,c,d))
                            for h in fs:
                                for g in gs:
                                    counts[2]+=1;record((a,b,c,d,e,h,g) if kind==26 else (a,b,c,d,h,f,g))
        expect=tuple(map(str,xs));assert expect in hits,(kind,idx)
        print(json.dumps(dict(type=kind,id=idx,H=H,boards=tested,counts=counts,hits=sorted(hits))),flush=True)

if __name__=='__main__':main(int(sys.argv[1]))
