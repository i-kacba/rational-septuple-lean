"""Find four square-mean lengths through the elliptic curve of two fixed lengths."""
from itertools import permutations, combinations, product
from math import gcd
from collections import Counter
import sys
from mw_search import Q,p,sq,sqrtq,small,certify,emit
def inG(v): return sq((1+v*v)/2)
def score(lengths):
    best=0; witness=None
    for d,a,b,c in permutations(lengths):
        u=a/d; v=b/d; z=d/c
        if z==1: continue
        s=(z*z-1)/(z*z+1); k=2*z/(z*z+1); tau=s/k
        ang=lambda w:(w*w-1)/(w*w+1)
        xx=[tau,(s+1)/k,(s-1)/k,(s+ang(u))/k,(s+ang(v))/k]
        vals=xx+[(tau-x)/(1+tau*x) for x in xx[-2:]]
        if not all(vals) or len(set(vals))!=7: continue
        gaps=certify(vals); ok=21-len(gaps)
        assert (ok==21)==inG(z*u*v)
        if ok>best: best=ok; witness=(vals,gaps)
    return best,witness
def run(t,depth,bits):
    U=p(str(t)); e=p.ellinit([0,1+U*U,0,U*U,0]); P=p([1,p(str(2*sqrtq((1+t*t)/2)))]); O=p('[0]'); rank=p.ellrank(e,0); basis=list(rank[3]); tors=p.elltors(e); tor=[O]
    for u,n in zip(tors[2],tors[1]): tor=[p.elladd(e,a,p.ellmul(e,u,i)) for a in tor for i in range(int(n))]
    n=len(basis); bound={0:0,1:depth,2:min(depth,9),3:min(depth,5)}.get(n,3); combos=product(range(-bound,bound+1),repeat=n); mts=[[p.ellmul(e,g,2*i) for i in range(-bound,bound+1)] for g in basis]; ts={}; found={};
    for T in tor:
        t2=p.ellmul(e,T,2); ts[str(t2)]=p.elladd(e,P,t2)
    for co in combos:
        R=O
        for m,i in zip(mts,co): R=p.elladd(e,R,m[i+bound])
        for T in ts.values():
            V=p.elladd(e,R,T)
            if len(V)!=2: continue
            X=V[0]
            if max(int(X.numerator()).bit_length(),int(X.denominator()).bit_length())>2*bits: continue
            v=sqrtq(Q(str(X))); assert v*v==Q(str(X)) and inG(v) and inG(v/t)
            if v not in (1,t): found[v]=1; found[t/v]=1
    vs=list(found); best=0; quads=0; para=0
    for a,b in combinations(vs,2):
        if not inG(a/b): continue
        quad=[Q(1),t,a,b]; quads+=1; para+=(a*b==t or a/b==t or b/a==t); ok,w=score(quad)
        if ok>best: best=ok; emit('mean-quad',t=t,values=quad,score=ok,witness=w)
        if ok==21: emit('SEPTUPLE',values=w[0])
    emit('mean-curve',t=t,rank=[int(x) for x in rank[:2]],ngen=n,neighbors=len(vs),pairs=len(vs)*(len(vs)-1)//2,quads=quads,para=para,best=best)
if __name__=='__main__':
    lo,hi,depth,bits=map(int,sys.argv[1:]); us=set()
    for m in range(lo,hi+1):
        for n in range(1,m):
            if (m-n)%2 and gcd(m,n)==1:
                a=m*m-n*n+2*m*n; b=abs(m*m-n*n-2*m*n); us.add(Q(a,b))
    for t in sorted(us,key=lambda v:max(v.numerator,v.denominator)): run(t,depth,bits)
