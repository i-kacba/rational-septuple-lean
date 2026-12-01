"""Use PARI rank points in addition to the two witnessed orbit generators."""
from itertools import product
from collections import Counter
from mw_search import *
from rotated_extensions import family
def run(f):
    old,new,tau=family(f); h=sqrtq(1+tau*tau);s=tau/h;k=1/h;S=p(str(s));E=p.ellinit([0,-1,0,-S*S,S*S]);rank=p.ellrank(E,0);O=p('[0]');T=p('[1,0]')
    def point(z):
        x=s*s-s*k*z;y=sqrtq((x-1)*(x*x-s*s));return p([p(str(x)),p(str(y))])
    A=point(new[0]);B=point(new[2]);d=1-Q(str(A[0]));pool=[A,B,p([0,S]),*list(rank[3])]; gens=[];heights=[]
    for ht,txt,P in sorted([(float(p.ellheight(E,P)),str(P),P) for P in pool],key=lambda v:(v[0],v[1])):
        if ht<1e-10:continue
        mat=p.ellheightmatrix(E,p([*gens,P]));det=float(p.matdet(mat));prod=ht
        for hh in heights:prod*=hh
        if abs(det)>1e-8*prod:gens.append(P);heights.append(ht)
    tors=p.elltors(E);tor=[O]
    for T0,size in zip(tors[2],tors[1]): tor=[p.elladd(E,Q,p.ellmul(E,T0,n)) for Q in tor for n in range(int(size))]
    n=len(gens);dep=4 if n>=4 else 6;ms=[[p.ellmul(E,G,i) for i in range(-dep,dep+1)] for G in gens]; cnt=Counter();seen=set()
    for co in product(range(-dep,dep+1),repeat=n):
        if next((i for i in co if i),0)<0:continue
        R=O
        for m,i in zip(ms,co):R=p.elladd(E,R,m[i+dep])
        for tt in tor:
            U=p.elladd(E,R,tt)
            if len(U)!=2:continue
            xx=U[0]
            if max(int(xx.numerator()).bit_length(),int(xx.denominator()).bit_length())>1100:continue
            X=Q(str(xx));
            if X==1 or not sq((1-X)/d):continue
            z=(s*s-X)/(s*k);w=(tau-z)/(1+tau*z);
            if not z or not w or z==w or any(y in new for y in (z,w)):continue
            pair=tuple(sorted((z,w)));
            if pair in seen:continue
            seen.add(pair);score=11+2*sum(sq(1+u*z) for u in new[:4])+sum(sq(1+u*new[4]) for u in pair);cnt[score]+=1
            if score>=18:
                vals=new+list(pair);gaps=certify(vals);assert score==21-len(gaps);emit('seeded-record',f=f,score=score,values=vals,gaps=gaps)
    emit('seeded-rank',f=f,rank=list(map(int,rank[:2])),ngen=n,counts=cnt)
if __name__=='__main__':
    for f in map(Q,['3/4','5/12','8/15','20/21','7/24','12/35','9/40','28/45']):run(f)
