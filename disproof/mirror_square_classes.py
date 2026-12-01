"""Detect geometric independence of the two Kummer characters on normalized mirror planes."""
from mirror_planes import Pari, json, Path
from mirror_scan import integral
import sys

def classes(p,F,x,y):
    two_parent=set()
    for q in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        if not (integral(p,F,x,y,q) or integral(p,F,y,x,q)):continue
        vals=[set(),set(),set()];fx=F.deriv(x);fy=F.deriv(y)
        for j in range(q):
            h=F.subst(y,p.Mod(j,q))
            if not h:continue
            for a in p.polrootsmod(h,q):
                if not fx.subst(x,a).subst(y,j) and not fy.subst(x,a).subst(y,j):continue
                i=int(a);L=i*(1+2*j-j*j-i)%q
                if L in (0,1):continue
                for s,t in zip(vals,[L,1-L,L*(1-L)]):s.add(pow(t%q,(q-1)//2,q))
        for k,s in enumerate(vals):
            if len(s)==2:two_parent.add(k)
        if len(two_parent)==3:break
    return sorted(two_parent)

if __name__=='__main__':
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    x,y=p('u'),p('y');cache=Path(sys.argv[1]);seen={}
    for path in sorted(cache.glob('5*.json')):
        for i,(pol,e) in enumerate(json.loads(path.read_text())):
            if e!=1:continue
            if pol in seen:r=seen[pol]
            else:r=seen[pol]=classes(p,p(pol.replace('**','^')),x,y)
            print(path.stem,i+1,r,flush=True)
