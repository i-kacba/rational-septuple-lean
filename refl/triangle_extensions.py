"""Extend square-mean triples on their elliptic curve and midpoint quintuples by regularity."""
import sys, json
from itertools import combinations, permutations, product
from math import gcd
from collections import Counter
from mw_search import Q,p,sqrtq,sq,certify,emit
from means_mw import inG,score
def regular(xs):
    if len(xs)==3:
        a,b,c=xs; s=a+b+c+2*a*b*c; t=2*sqrtq((1+a*b)*(1+a*c)*(1+b*c))
        return [s+t,s-t]
    a,b,c,d=xs; h=a*b*c*d;
    if h==1:return []
    root=Q(1)
    for u,v in combinations(xs,2): root*=1+u*v
    N=sum(xs)*(1+h)+2*(a*b*(c+d)+c*d*(a+b)); t=2*sqrtq(root);return [(N+t)/(1-h)**2,(N-t)/(1-h)**2]
def extend(core,tau=None):
    candidates=set()
    for n in (3,4):
        for sub in combinations(core,n): candidates.update(regular(sub))
    candidates.difference_update([0,*core]);
    if tau!=None: candidates.update((tau-y)/(1+tau*y) for y in list(candidates) if 1+tau*y); candidates.difference_update([0,*core])
    bonds={u:sum(sq(1+x*u) for x in core) for u in candidates}
    ordered=sorted(candidates,key=bonds.get,reverse=True); best=(0,None); base=len(core)*(len(core)-1)//2;
    for i,u in enumerate(ordered):
        for v in ordered[i+1:]:
            if base+bonds[u]+bonds[v]+1<=best[0]:break
            num=base+bonds[u]+bonds[v]+sq(1+u*v);
            if num>best[0]: best=(num,core+[u,v])
    return best, [u for u in ordered if bonds[u]==len(core)]
def make_midpoint(z,u):
    s=(z*z-1)/(z*z+1); k=2*z/(z*z+1);t=s/k; x=(s+(u*u-1)/(u*u+1))/k; y=(t-x)/(1+t*x);return [t,(s+1)/k,(s-1)/k,x,y]
def search_mean(A,B,C,bound,bits):
    coeff=[2*A*A,2*B*B,2*C*C]; aa,bb,cc=coeff; e=p.ellinit([0,aa+bb+cc,0,aa*bb+aa*cc+bb*cc,aa*bb*cc]); rank=p.ellrank(e,0); pts=list(rank[3]); O=p('[0]'); n=len(pts); lim=bound if n<=2 else min(bound,3 if n==3 else 2); mts=[[p.ellmul(e,P,2*i) for i in range(-lim,lim+1)] for P in pts]; found=set(); tested=0; tor=[O]; tors=p.elltors(e)
    for T,sz in zip(tors[2],tors[1]): tor=[p.elladd(e,U,p.ellmul(e,T,i)) for U in tor for i in range(int(sz))]
    tors2={str(V):V for P in tor for V in [p.ellmul(e,P,2)]}
    for co in product(range(-lim,lim+1),repeat=n):
        if next((i for i in co if i),0)<0: continue
        R=O
        for m,i in zip(mts,co):R=p.elladd(e,R,m[i+lim])
        for T in tors2.values():
            P=p.elladd(e,R,T)
            if len(P)!=2:continue
            X=P[0]/2
            if X<0 or max(int(X.numerator()).bit_length(),int(X.denominator()).bit_length())>2*bits: continue
            tested+=1
            if p.issquare(X):
                h=sqrtq(Q(str(X)));
                if h and h not in (A,B,C):
                    found.add(h); assert all(inG(h/L) for L in (A,B,C))
    return tested,found,[int(i) for i in rank[:2]],n
if __name__=='__main__':
    op=sys.argv[1]; prev=0; total=Counter();
    for line in open(sys.argv[2]):
        if not line.startswith('T '):continue
        L=list(map(int,line.split()[1:]));
        if op=='mw':
            tested,found,rank,n=search_mean(*L,3,270)
            emit('triple-curve',L=L,tested=tested,found=sorted(found),rank=rank,ngen=n);
            for H in found:
                val,w=score([Q(x) for x in L]+[H]);emit('four',L=L,H=H,score=val,witness=w)
        elif op=='regular':
            inputs=set()
            for a,b,c in permutations(L):
                z=Q(a,c); u=Q(b,a); core=make_midpoint(z,u); key=tuple(sorted(core));
                if key in inputs or not all(core) or len(set(core))!=5: continue
                inputs.add(key); assert not certify(core);best,hits=extend(core,core[0]); total[best[0]]+=1
                if best[0]>prev or hits:
                    gaps=certify(best[1]); assert best[0]==21-len(gaps);emit('record',L=L,score=best[0],core=core,values=best[1],gaps=gaps,six=hits);prev=max(prev,best[0])
                for H in hits:
                    S=core+[H,(core[0]-H)/(1+core[0]*H)];assert not certify(S);emit('SEPTUPLE',values=S)
    if op=='regular':emit('totals',counts=total)
