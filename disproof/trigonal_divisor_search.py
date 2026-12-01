"""Search for another independent class among quadratic and cubic factors of (1,1) sections.

At each good prime factor the slope algebra. Each finite-field norm of the
tritangent section gives a quadratic character. Keep the even-degree factors
and pair the odd-degree factors to remove common rational scalars. A character
row inconsistent with the three known basis columns detects a new class,
since the known subgroup is 2-saturated. A consistent system is inconclusive.
"""
from cypari2 import Pari
from itertools import product
from math import gcd
from collections import Counter
from itertools import permutations
from sympy import primerange
from flint import nmod_poly
from trigonal_tritangents import HERE
import json
p=Pari(); p.default('nbthreads',1); x=p('x')
# x=(k-4)/4, y=(l+12)/4
coef=[-4*x*x+6*x-2,3*x**3-6*x*x-2*x+3,3*x**3+x*x-3*x-1,x*x+x]
def restrict(a,b,c,d):
    t=-(a+b*x);s=c+d*x
    return sum(u*t**i*s**(3-i) for i,u in enumerate(coef))
def vec(v):return tuple(int(v.polcoef(i)) for i in range(v.poldegree()+1))
def normvec(v):
    den=int(p.denominator(v,1));return [den,*vec(v*den)]
def scan(H):
    divisors={};types=Counter()
    for a,b,c,d in product(range(-H,H+1),repeat=4):
        t=(a,b,c,d)
        if gcd(*t)!=1 or next(i for i in t if i)<0 or a*d==b*c:continue
        f=restrict(*t);facs,es=p.factor(f)
        for h,e in zip(facs,es):
            deg=h.poldegree()
            if deg not in (2,3):continue
            y=p.lift(p.Mod(-(a+b*x),h)/p.Mod(c+d*x,h));X=vec(h);Y=tuple(normvec(y))
            divisors.setdefault((X,Y),t)
        types[tuple(sorted([int(h.poldegree()) for h,e in zip(facs,es) for _ in range(int(e))]+[1]*(6-int(f.poldegree()))))]+=1
    out=[[list(h),list(y),list(t)] for (h,y),t in divisors.items()]
    print(H,len(out),Counter(len(h)-1 for h,_,_ in out),types,flush=True)
    return out


def search(height,limit):
    data=json.loads((HERE/'trigonal_tritangents.json').read_text()); divs=scan(height)
    def rank(xs):
        span={0}
        for x in xs:span|={v^x for v in span}
        return len(span).bit_length()-1
    constraints=[set() for _ in divs]; histories=[[] for _ in divs]; used=[]
    for prime in primerange(7,limit):
        P=int(prime); F=lambda arr:nmod_poly(arr,P); t=F([0,1]); zero=F([])
        try:h,A,C=[F([n*pow(d,-1,P)%P for n,d in row]) for row in (data[0],data[1],data[2])]
        except ValueError:continue
        if h.degree()!=120 or h.gcd(h.derivative()).degree():continue
        inv=h.derivative().xgcd(h)[1];a=(A*inv)%h;c=(C*inv)%h; basis=[a+t,a+t+c+1,t]; fs=[f for f,e in h.factor()[1]]
        def bit(f,v):
            w=int(f.resultant(v))%P
            return None if not w else int(pow(w,(P-1)//2,P)!=1)
        conditions=[]
        for f in fs:
            bits=[bit(f,v) for v in basis]
            if None not in bits:conditions.append((f,sum(z<<j for j,z in enumerate(bits))))
        if not conditions:continue
        for i,(co,Y,sect) in enumerate(divs):
            if not (co[-1]*Y[0])%P:continue
            g=F(co);n=g.degree();y=(F(Y[1:])*pow(Y[0],-1,P))%g; xy=(t*y)%g; M=[]
            for j in range(n):
                w=t**j;X=t*w%g; Yy=y*w%g; XY=xy*w%g; M.append([a*int(w[k])+t*int(X[k])+c*int(Yy[k])+int(XY[k]) for k in range(n)])
            D=zero
            for perm in permutations(range(n)):
                d=F([1]);sgn=(-1)**sum(u>v for j,u in enumerate(perm) for v in perm[j+1:]);
                for j in range(n):d=(d*M[j][perm[j]])%h
                D+=d*sgn
            odd=None
            for f,bits in conditions:
                z=bit(f,D)
                if z is None:continue
                v=bits+8*z
                if f.degree()%2:
                    if odd is None:odd=v;continue
                    v^=odd
                if v not in constraints[i]:histories[i].append((P,v));constraints[i].add(v)
            s=constraints[i]
            if rank(s)>rank(x%8 for x in s):print('INDEPENDENT',i,co,Y,sect,histories[i],flush=True);raise SystemExit
        used.append(P)
        if len(used)%25==0:print('usable primes',len(used),'max rank',max(rank(v) for v in constraints),flush=True)
    print('none',len(used),'primes; observed ranks',Counter(rank(s) for s in constraints),flush=True)

if __name__=='__main__':
    import argparse
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--height',type=int,default=12)
    args.add_argument('--prime-limit',type=int,default=1500)
    options=args.parse_args()
    search(options.height,options.prime_limit)
