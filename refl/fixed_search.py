"""Find fixed-point plus paired reflection configurations on a genus-three curve."""
from itertools import combinations
from math import gcd
import sys
from mw_search import p,Q,certify,sq,emit
x=p('x'); base=1+x*x
def run(a,b,height):
    D=a*a+b*b; f=Q(a,b); L=(b+a)*(1-x*x)-2*(b-a)*x; N=L*L-D*base**2
    poly=D*((a*D*base**2)**2-(b*N)**2); pts=p.hyperellratpoints(poly,height)
    vs=set()
    def record(v):
        z=abs(v)
        if z and z!=f and f*z!=1 and z!=1: vs.add(z)
    for pt in pts:
        t=Q(str(pt[0])); ln=(b+a)*(1-t*t)-2*(b-a)*t
        record((ln*ln-D*(1+t*t)**2)/(f*D*(1+t*t)**2))
    if sq((1+f*f)*(1-(2/(1+f*f))**2)): record(2/(1+f*f))
    def vals(z): return ((f+z)/(1-f*z),(f-z)/(1+f*z))
    edges={v:set() for v in vs}; best=0;
    for v in vs: assert not certify([f,*vals(v)])
    for v,w in combinations(vs,2):
        if not (sq((1+f*f)*(1+v*w)) and sq((1+f*f)*(1-v*w))): continue
        edges[v].add(w);edges[w].add(v); xs=[f,*vals(v),*vals(w)]; assert not certify(xs);best=max(best,5);emit('fixed-five',f=f,values=xs)
        for u in edges[v]&edges[w]:
            seven=xs+list(vals(u)); assert not certify(seven);best=7;emit('SEPTUPLE',f=f,values=seven)
    emit('fixed-curve',f=f,orbits=len(vs),best=max(best,3 if vs else 0),examples=list(vs)[:3])
if __name__=='__main__':
    lo,hi,height=map(int,sys.argv[1:]);
    for h in range(lo,hi+1):
        for l in range(1,h):
            if gcd(h,l)==1:
                for a,b in ((h,l),(l,h)): run(a,b,height)
