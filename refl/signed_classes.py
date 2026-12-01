"""Cross bonds for ±a,±b,±c via square classes of ab,ac,bc."""
import sys
from math import gcd,isqrt
from itertools import combinations,product
from collections import defaultdict,Counter
from mw_search import Q,sq,sqrtq,certify,emit,p
from triangle_extensions import regular
def kernel_table(N):
    k=list(range(N+1))
    for n in range(2,isqrt(N)+1):
        if k[n]!=n:continue
        for v in range(n*n,N+1,n*n):
            while k[v]%(n*n)==0:k[v]//=n*n
    return k
def scls(a,b):return a*b//gcd(a,b)**2
def inputs(H,cutoff,multiples,maxbits):
    sf=kernel_table(2*H); groups=defaultdict(dict); seeds=defaultdict(list);
    for b in range(2,H+1):
        for a in range(1,b):
            if gcd(a,b)!=1:continue
            N=scls(scls(sf[a],sf[b]),scls(sf[b-a],sf[b+a]));
            if N>cutoff:continue
            h=Q(4*a*b*(b*b-a*a),(a*a+b*b)**2); groups[N][h]=1;
            if N<=300 and len(seeds[N])<3:seeds[N].append(Q(a,b))
    if multiples:
        for D,ss in seeds.items():
            e=p.ellinit([0,0,0,-D*D,0]); tors=[p('[0]'),p([D,0]),p([-D,0]),p([0,0])];
            for v in ss:
                q=sqrtq(D**3*v*(1-v*v)); P=p([p(str(-D*v)),p(str(q))]);
                for n in range(1,multiples+1):
                    R=p.ellmul(e,P,n)
                    for T in tors:
                        W=p.elladd(e,R,T);
                        if len(W)==1:continue
                        t=Q(str(W[0]))/(-D);
                        if 0<t<1:
                            h=4*t*(1-t*t)/(1+t*t)**2;
                            if h.denominator.bit_length()<maxbits: groups[D][h]=1
    return groups
def main(H,cutoff,multiples,maxbits):
    groups=inputs(H,cutoff,multiples,maxbits); ds=sorted(groups);cnt=Counter();best=0;ns=0;
    emit('inputs',nclass=len(ds),nvalue=sum(map(len,groups.values())))
    for i,D in enumerate(ds):
        for E in ds[i+1:]:
            F=scls(D,E)
            if F<=E or F not in groups:continue
            cnt['class_triples']+=1
            for u,v,w in product(groups[D],groups[E],groups[F]):
                cnt['triples']+=1; ab2=[u*v/w,u*w/v,v*w/u]; idx=[i for i,x in enumerate(ab2) if sq(1-x)]
                if len(idx)<2:continue
                cnt['two_internal']+=1; vals=[sqrtq(q) for q in ab2]; a,b=[vals[i] for i in idx[:2]]; c=next(i for i in vals if i not in (a,b)); core=[a,-a,b,-b]; six=core+[c,-c];
                if len(idx)==3:cnt['six']+=1;assert not certify(six);emit('signed-six',values=six)
                ext=set(regular(core))
                for sub in combinations(six,4):
                    if set(sub)==set(core) or not all(sq(1+x*y) for x,y in combinations(sub,2)):continue
                    ext.update(regular(sub))
                ext={x for x in ext if x and x not in six};
                if not ext:continue
                marginal,d=max((sum(sq(1+x*y) for x in six),y) for y in ext);score=12+len(idx)+marginal;
                if score>best or score==21:
                    seven=six+[d];gaps=certify(seven);assert score==21-len(gaps);emit('record',score=score,values=seven,gaps=gaps);best=score
    emit('totals',counts=cnt,best=best)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
