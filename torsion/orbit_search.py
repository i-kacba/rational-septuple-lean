from quotient import *
from pathlib import Path
from itertools import product
from math import prod
import sys
x=p('x')

def rt(z):return F(isqrt(z.numerator),isqrt(z.denominator))

def search(k,height,lim):
    abc,K,rr,d,H,E2,E3=setup(k);a,b,c=abc;h=a*b*c;Ff=prod(v-K*x*x for v in d);Ff*=p.denominator(Ff,1)**2
    vv={F(str(pt[0]))**2 for pt in p.hyperellratpoints(Ff,height)};rank=p.ellrank(E3,0);gs=list(rank[3]);tor=p.elltors(E3);seen=set()
    for co in product(range(-lim,lim+1),repeat=len(gs)):
        if any(co) and next(n for n in co if n)<0:continue
        P=p([0]);
        for n,G in zip(co,gs):P=p.elladd(E3,P,p.ellmul(E3,G,n))
        for i in range(int(tor[1][0])):
            for j in range(int(tor[1][1])):
                Q=p.elladd(E3,P,p.elladd(E3,p.ellmul(E3,tor[2][0],i),p.ellmul(E3,tor[2][1],j)))
                if len(Q)<2 or not Q[0]:continue
                X=F(str(Q[0]))
                if X in seen:continue
                seen.add(X);Z=H/X
                if rational_square(Z):vv.add(Z)
    roots=(-b*c,-a*c,-a*b);del1=sum((1-u)*(1-v) for u,v in combinations(roots,2));ff=prod(1-u for u in roots);results=[]
    for v in sorted(vv):
        xx=rr[0]+d[0]-K*v;pol=(x-xx)*(x-1)**2+2*del1*(x-1)+4*ff;fac=p.factor(pol);rrr=tuple(F(str(-p.polcoef(f,0)/p.polcoef(f,1))) for f in fac[0] if p.poldegree(f)==1);
        if len(set(rrr))<3:results.append((v,'nonsplit or repeated'));continue
        ys=(*abc,-1/a,*(u/h for u in rrr));bad=[(i,j) for i,j in combinations(range(7),2) if not rational_square(1+ys[i]*ys[j])];
        results.append((v,'7/7' if len(set(ys))==7 and 0 not in ys and not bad else f'failed {len(bad)} edges, distinct {len(set(ys))}',ys))
    return len(seen),results

if __name__=='__main__':
    import re
    for line in Path(__file__).with_name('quotient_search.log').read_text().splitlines():
        if not re.search(r'\[[1-9], [1-9]\] \[[1-9], [1-9]\]',line):continue
        k=F(line.split()[0]);num,res=search(k,int(sys.argv[1]),int(sys.argv[2]));print(k,'quotient abscissae',num,'candidate square z^2',res,flush=True)
