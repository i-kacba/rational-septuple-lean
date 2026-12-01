"""Generate sign-symmetric quadruples by fixing t=ab and taking a two-descent coset."""
from itertools import product, combinations
from math import gcd
import sys
from collections import Counter,defaultdict
from mw_search import p,Q,sq,sqrtq,certify,emit
from triangle_extensions import regular,extend
def gen(t,bound,bits):
    T=p(str(t)); e=p.ellinit([0,1+T*T,0,T*T,0]); rank=p.ellrank(e); basis=list(rank[3]); tor=[p('[0]')]; tors=p.elltors(e);
    for H,num in zip(tors[2],tors[1]):tor=[p.elladd(e,P,p.ellmul(e,H,i)) for P in tor for i in range(int(num))]
    cos={str(D):p.elladd(e,D,p('[-1,0]')) for P in tor for D in [p.ellmul(e,P,2)]};n=len(basis); bound=bound if n<=2 else min(bound,3 if n==3 else 2); mts=[[p.ellmul(e,B,2*i) for i in range(-bound,bound+1)] for B in basis];pairs=set()
    for co in product(range(-bound,bound+1),repeat=n):
        if next((j for j in co if j),0)<0:continue
        R=p('[0]')
        for m,i in zip(mts,co):R=p.elladd(e,R,m[i+bound])
        for H in cos.values():
            P=p.elladd(e,R,H);
            if len(P)!=2:continue
            X=-P[0];
            if X<=0 or max(int(X.numerator()).bit_length(),int(X.denominator()).bit_length())>2*bits:continue
            a=sqrtq(Q(str(X))); b=t/a;
            assert a*a==Q(str(X)) and sq(1-a*a) and sq(1-b*b);
            if a!=b and a!=1 and b!=1:pairs.add(tuple(sorted([a,b])))
    return pairs,list(map(int,rank[:2])),n
def run(lo,hi,bound,bits):
    pars=set();best=0; total=Counter();adj=defaultdict(set)
    for d in range(lo,hi+1):
        for n in range(1,d):
            if gcd(n,d)==1:
                u=Q(n,d); pars.add(4*u*(1-u*u)/(1+u*u)**2)
    for t in sorted(pars,key=lambda q:q.denominator):
        pairs,rank,ngen=gen(t,bound,bits); n_extensions=0;
        for a,b in pairs:
            core=[a,-a,b,-b];assert not certify(core);adj[a].add(b);adj[b].add(a);
            for c in adj[a]&adj[b]:
                vals=core+[c,-c];assert not certify(vals);emit('signed-six',values=vals)
            candidates=set()
            for sub in combinations(core,3): candidates.update(regular(sub))
            candidates.update(regular(core));candidates={abs(c) for c in candidates if c and abs(c) not in (a,b)}
            for c in candidates:
                v=core+[c];
                if not all(sq(1+c*x) for x in core):continue
                n_extensions+=1; v6=v+[-c];gap=certify(v6);
                if not gap: emit('signed-six',values=v6,source='regular');
                extra=set();
                for sub in combinations(v,4):extra.update(regular(sub))
                for sub in combinations(v,3):extra.update(regular(sub))
                extra={abs(x) for x in extra if x and abs(x) not in (a,b,c)};
                if not extra:continue
                expected=15-len(gap); hits=max((sum(sq(1+x*y) for y in v6),x) for x in extra); score=expected+hits[0]; total[score]+=1;
                if score>best or score==21:
                    vals=v6+[hits[1]]; gaps=certify(vals);assert score==21-len(gaps);emit('record',t=t,score=score,values=vals,gaps=gaps);best=score
        emit('signed-mw',t=t,rank=rank,ngen=ngen,quads=len(pairs),extensions=n_extensions)
    emit('totals',counts=total)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
