from midpoint import *
from itertools import product
import gmpy2,sys

def rt(x):return F(isqrt(x.numerator),isqrt(x.denominator))

def check(a,lim=3):
    E=p.ellinit([0,1+a*a,0,a*a,0]); r=p.ellrank(E);gens=r[3];tors=p.elltors(E);T0=[1,rt(2*(1+a*a))];T=p.ellmul(E,tors[2][0],2);assert len(T)>1
    count=0; near=[];sept=[]; seen=set(); ts=[]
    for vec in product(range(-lim,lim+1),repeat=len(gens)):
        Q=T0
        for n,P in zip(vec,gens):Q=p.elladd(E,Q,p.ellmul(E,P,2*n))
        if len(Q)<2:continue
        u=rt(F(str(Q[0])));v=a/u; u=min(u,v)
        if u in seen or u in (1,a) or u==v==a/u and u*u==a:continue
        seen.add(u);ts.append(u)
    # For each pair, the two required classes have integer forms.
    for u,v in combinations(ts,2):
        i,j=u.as_integer_ratio();k,l=v.as_integer_ratio();A,B=a.as_integer_ratio()
        h1=2*((i*l)**2+(j*k)**2);h2=2*((A*j*l)**2+(B*i*k)**2)
        c1=gmpy2.is_square(h1);c2=gmpy2.is_square(h2)
        if c1 or c2:near.append((u,v,c1,c2))
        if c1 and c2:sept.append((u,v))
    return r[:2],len(ts),near,sept

if __name__=='__main__':
 g=edges(40000);pairs={F(7),F(41)}
 for m,nn in g.items():
    for n in nn:
        for z in g.get(n,set())&nn:
            if gcd(m,n,z)==1:pairs.update([F(n,m),F(z,m),F(z,n)])
 for a in sorted(pairs,key=lambda k:max(k.numerator,k.denominator)):
    try:
        r,n,near,sept=check(a,int(sys.argv[1]));print(a,'rank',r,'points',n,'4-cliques',near,'7',sept,flush=True)
    except Exception as err:print(a,err,flush=True)
