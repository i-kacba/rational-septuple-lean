from known import *
from functools import reduce
from math import gcd,lcm

def factors(n):
 z=p.factorint(abs(n));return {int(ell):int(k) for ell,k in zip(z[0],z[1])}

def sf(v):return (-1 if v<0 else 1)*prod(l for l,e in factors(v.numerator).items() if e%2)*prod(l for l,e in factors(v.denominator).items() if e%2)

def model(root):
    x0=-1/root; tail=[a for a in xs if a!=root];L=root*prod(1+a*x0 for a in tail);ell=sf(L);beta=[-ell*a/(1+a*x0) for a in tail];beta0=beta[0];beta=[v-beta0 for v in beta];den=lcm(*(v.denominator for v in beta));scale=prod(l**((e+1)//2) for l,e in factors(den).items());roots=[int(b*scale**2) for b in beta];g=gcd(*roots);g=prod(l**(e//2) for l,e in factors(g).items());roots=[r//g**2 for r in roots];return sorted(roots)

if __name__=='__main__':
 for v in xs:
  rr=model(v);S=sorted({2,*(ell for i,j in combinations(rr,2) for ell in factors(i-j))});print('root',v,'digits',len(str(max(map(abs,rr)))),'primes',len(S),max(S),rr,S,flush=True)

class BinarySpace:
    def __init__(self):self.rows={}
    def reduce(self,v):
        for k in sorted(self.rows,reverse=True):
            if v>>k&1:v^=self.rows[k]
        return v
    def add(self,v):
        v=self.reduce(v)
        if v:self.rows[v.bit_length()-1]=v
    def __len__(self):return len(self.rows)

def local_class(n,ell):
    if ell==0:return int(n<0)
    assert n!=0
    e=0
    while n%ell==0:n//=ell;e^=1
    if ell==2:return e+{1:0,3:6,5:4,7:2}[n%8]
    return e+2*int(pow(n%ell,(ell-1)//2,ell)==ell-1)

def val(n,ell):
    v=0
    while n%ell==0:n//=ell;v+=1
    return v

def compute(debug=True):
    rr=model(xs[-1]); bad=sorted({2,*(ell for i,j in combinations(rr,2) for ell in factors(i-j))}); vb=[-1]+bad; dimension=4*len(vb);constraints=BinarySpace(); print('roots',rr,'S',bad)
    for ell in [0]+bad:
        img=BinarySpace(); gap={0:1,2:3}.get(ell,2);wanted={0:2,2:6}.get(ell,4)
        def add(c):
            if reduce(int.__xor__,c)==0:img.add(sum(l<<(i*gap) for i,l in enumerate(c[:4])))
        for r in rr:add([local_class(r-s if r!=s else prod(r-j for j in rr if j!=r),ell) for s in rr]);
        def xpoint(x):
            if x not in rr:add([local_class(x-r,ell) for r in rr])
        if ell==0:
            for a,b in zip(rr,rr[1:]):xpoint((a+b)//2)
        elif len(img)<wanted:
            depth=max(val(i-j,ell) for i,j in combinations(rr,2))+4
            for d in range(depth+1):
                M=ell**d
                for r in rr:
                    for k in range(1,max(32,ell)):
                        if k%ell: xpoint(r+k*M)
                        if len(img)==wanted:break
                    if len(img)==wanted:break
                if len(img)==wanted:break
        if debug:print('place',ell,'local independent found',len(img),'of',wanted,flush=True)
        if len(img)!=wanted:continue # Omitting an incomplete place preserves the upper bound.
        cols=[img.reduce(local_class(v,ell)<<(i*gap)) for i in range(4) for v in vb]
        for k in range(4*gap):constraints.add(sum(((r>>k)&1)<<i for i,r in enumerate(cols)))
    print('ambient',dimension,'independent constraints',len(constraints),'Selmer dimension bound',dimension-len(constraints),'rank bound',dimension-len(constraints)-4,flush=True)

    return vb,constraints

if __name__=='__main__':compute()
