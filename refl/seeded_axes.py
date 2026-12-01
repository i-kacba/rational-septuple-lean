"""Search for a third orbit on the explicitly populated nonzero-angle axes."""
from itertools import product
from math import gcd
from collections import Counter
import sys
from mw_search import Q,p,sq,sqrtq,certify,emit
from rotated_extensions import family
def run(f,depth,bits):
    old,new,tau=family(f);h=sqrtq(1+tau*tau);s=tau/h;k=1/h;S=p(str(s));E=p.ellinit([0,-1,0,-S*S,S*S]); T=p('[1,0]'); P0=p([0,S]);
    def point(z):
        X=s*s-s*k*z;Y=sqrtq((X-1)*(X*X-s*s));return p([p(str(X)),p(str(Y))])
    A=point(new[0]);B=point(new[2]);R=p.ellsub(E,B,A);d=1-Q(str(A[0]));
    basis=[R,p.ellmul(E,A,2),p.ellmul(E,P0,2)];muls=[[p.ellmul(E,G,j) for j in range(-depth,depth+1)] for G in basis];
    seen=set();score_counts=Counter(); best=0;gap_counts=Counter()
    for co in product(range(-depth,depth+1),repeat=3):
        U=A
        for m,j in zip(muls,co):U=p.elladd(E,U,m[j+depth])
        if len(U)!=2:continue
        xx=U[0]
        if max(int(xx.numerator()).bit_length(),int(xx.denominator()).bit_length())>bits:continue
        X=Q(str(xx));
        if X==1:continue
        z=(s*s-X)/(s*k);w=(tau-z)/(1+tau*z)
        if not z or not w or z==w or any(y in new for y in (z,w)):continue
        pair=tuple(sorted([z,w]));
        if pair in seen:continue
        seen.add(pair);assert sq((1-X)/d) and sq(1+z*w);
        na=sum(sq(1+z*u) for u in new[:2]);nb=sum(sq(1+z*u) for u in new[2:4]); nn=sum(sq(1+y*new[4]) for y in pair);nedge=11+2*(na+nb)+nn;score_counts[nedge]+=1;gap_counts[(na,nb)]+=1;
        if na+nb==4 or nedge>=19:
            vals=new+list(pair);gaps=certify(vals);assert nedge==21-len(gaps);emit('seed-record',f=f,score=nedge,values=vals,gaps=gaps)
        best=max(best,nedge)
    emit('seeded-axis',f=f,orbits=len(seen),best=best,counts=score_counts)
if __name__=='__main__':
    H,depth,bits=map(int,sys.argv[1:]);ss=set()
    for m in range(2,H+1):
        for n in range(1,m):
            if gcd(n,m)==1:
                u=Q(2*m*n,m*m-n*n);ss.add(min(u,1/u))
    for f in sorted(ss,key=lambda q:q.denominator):run(f,depth,bits)
