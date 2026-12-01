"""Order-four cycles on the induced curve of a reflected base triple."""
import sys
from itertools import product
from mw_search import p,Q,sq,sqrtq,certify,emit
def seeds(depth):
    e=p.ellinit([0,2,0,-8,0]);G=p('[-2,4]');O=p('[0]');fs=set()
    for i in range(1,depth+1,2):
        P=p.ellmul(e,G,i)
        for T in (O,p('[0,0]'),p('[2,0]'),p('[-4,0]')):
            U=p.elladd(e,P,T);x=Q(str(U[0])) if len(U)==2 else Q(0)
            if x>=0 or not sq(-x/2):continue
            f=sqrtq(-x/2)
            if f>0 and f!=1 and sq((1+f*f)/2) and sq(2-f*f):fs.add(f)
    return sorted(fs,key=lambda q:q.denominator)
def run(f,bound,bits):
    pp=(f*f-1)/2;r=sqrtq(1+pp); A=r;B=r*sqrtq(2-f*f); tau=-f/pp; h=(1+f*f)/(1-f*f);
    a,b=[(f*(2-r*r)+i*A*B)/(1-f*f) for i in (-1,1)]; core=[tau,a,b];assert not certify(core)
    cv=p.ellinit([0,p(str(pp+tau*tau*(1-pp))),0,p(str(tau*tau*pp*(pp+2-2*pp))),p(str(f*f))]);P0=p([0,p(str(-f))]);S=p([1,p(str(h*r))]);J=p([p(str(-pp)),0]);assert p.ellmul(cv,S,2)==J;
    if max(f.numerator.bit_length(),f.denominator.bit_length())<45:
        rank=p.ellrank(cv,0); gen=list(rank[3]); ranks=list(map(int,rank[:2])); extras=[P0];
    else:gen=[P0];ranks=None;extras=[]
    if not gen:gen=[P0]
    n=len(gen); bound=bound if n<3 else min(bound,4); muls=[[p.ellmul(cv,g,2*j) for j in range(-bound,bound+1)] for g in gen];ps=[]
    for co in product(range(-bound,bound+1),repeat=n):
        if next((i for i in co if i),0)<0 and ranks is None:continue
        R=P0
        for mm,i in zip(muls,co):R=p.elladd(cv,R,mm[i+bound])
        ps.append(R)
    for j in range(2,bound):ps.append(p.ellmul(cv,P0,2*j-1))
    seen=set(); best=0; tested=0;
    for P in ps:
        if len(P)!=2 or max(int(P[0].numerator()).bit_length(),int(P[0].denominator()).bit_length())>bits:continue
        orbit=[P]
        for j in range(3):orbit.append(p.elladd(cv,orbit[-1],S))
        if any(len(v)!=2 for v in orbit):continue
        vals=[Q(str(v[0]))/(-f) for v in orbit]; key=tuple(sorted(vals)); xs=core+vals
        if key in seen or not all(xs) or len(set(xs))!=7:continue
        seen.add(key); H=1+vals[0]*vals[2];K=1+vals[1]*vals[3]; tested+=1;assert H*K<0;
        assert K*(Q(str(P[0]))-1)**2==-(1+f*f)*(1+tau*vals[0])*H
        count=19+sq(H)+sq(K);
        if count>best:
            gaps=certify(xs);assert count==21-len(gaps);emit('order4-record',f=f,count=count,values=xs,gaps=gaps);best=count
    emit('order4-fibre',f=f,rank=ranks,tested=tested,best=best)
if __name__=='__main__':
    m,bound,bits=map(int,sys.argv[1:]);
    for f in seeds(m):run(f,bound,bits)
