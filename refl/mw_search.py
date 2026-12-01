"""Search reflection orbits on the elliptic quotient, over all square classes."""
from itertools import combinations, product
from math import gcd, isqrt
from fractions import Fraction as F
from collections import Counter
import argparse, json
from cypari2 import Pari
from gmpy2 import mpq as Q, is_square, isqrt as gsqrt
p = Pari(); p('default(nbthreads,1)'); p.allocatemem(8000000,240000000,silent=True)
def sq(x): return x>=0 and is_square(x.numerator) and is_square(x.denominator)
def sqrtq(x): return Q(gsqrt(x.numerator),gsqrt(x.denominator))
def small(x, bits): return max(x.numerator.bit_length(),x.denominator.bit_length())<=bits
def certify(values):
    xs=[F(str(x)) for x in values]
    assert all(xs) and len(set(xs))==len(xs)
    def square(v): return v>=0 and isqrt(v.numerator)**2==v.numerator and isqrt(v.denominator)**2==v.denominator
    return [(i,j) for (i,a),(j,b) in combinations(enumerate(xs),2) if not square(1+a*b)]
def emit(kind,**kwargs): print(json.dumps({'kind':kind,**kwargs},default=str),flush=True)
def search(f,depth,bits,rankeffort,vertices_hook=None):
    s=2*f/(1+f*f); k=(1-f*f)/(1+f*f); tau=s/k; S=p(str(s)); e=p.ellinit([0,-1,0,-S*S,S*S]); rank=p.ellrank(e,rankeffort); basis=list(rank[3]); tors=p.elltors(e); torsgens=list(tors[2]); O=p('[0]'); torsion=[O]
    for T,n in zip(torsgens,tors[1]): torsion=[p.elladd(e,P,p.ellmul(e,T,i)) for P in torsion for i in range(int(n))]
    classes=[]; orbits={}; coeffs=set(); n=len(basis); seen=0
    bound=depth if n<3 else min(depth,4 if n==3 else 3)
    muls=[[p.ellmul(e,B,i) for i in range(-bound,bound+1)] for B in basis]
    candidates=[O,p([0,S])]
    for co in product(range(-bound,bound+1),repeat=n):
        if co and next((c for c in co if c),0)<0: continue
        z=O
        for m,b in zip(muls,co): z=p.elladd(e,z,m[b+bound])
        if len(z)==1 or max(int(z[0].numerator()).bit_length(),int(z[0].denominator()).bit_length())<bits+15: candidates.append(z)
    for z in candidates:
        for T in torsion:
            P=p.elladd(e,z,T)
            if len(P)!=2: continue
            X=Q(str(P[0]));
            if not small(X,bits) or X==1: continue
            Z=(s*s-X)/(1-X); x=(s*s-X)/(s*k); y=(s*s-Z)/(s*k)
            if not x or not y or x==y: continue
            if x>y: X,Z,x,y=Z,X,y,x
            if X in orbits: continue
            d=1-X
            for j,rep in enumerate(classes):
                if sq(d/rep): break
            else: j=len(classes); classes.append(d)
            root2=1+x*y
            assert sq(root2)
            orbits[X]=(j,x,y,sqrtq(root2))
    if vertices_hook is not None: vertices_hook(f,s,k,tau,orbits,classes)
    def compare(A,B):
        U=s*s*(1-A-B)+A*B; V=s*s-A*B
        return int(sq(U))+int(sq(V/(1-B)))
    cnt=Counter(); best=0; sample=0; best7=0; anchored=0
    for j,d in enumerate(classes):
        vs=[v for v,data in orbits.items() if data[0]==j]; isanch=sq(d); anchored+=len(vs)*isanch
        edges={v:set() for v in vs}; partial={v:set() for v in vs}; rmap={orbits[v][3]:v for v in vs}; reg=0
        for A,B in combinations(vs,2):
            t=compare(A,B); cnt['pairs']+=1; cnt['single']+=(t==1); cnt['both']+=(t==2)
            x,y,r=orbits[A][1:]; z,w,q=orbits[B][1:]
            if (r==f*q or q==f*r) and r*q!=0:
                reg+=1; cnt['regular']+=1; cnt['reg_edges']+=t==2; emit('regular-orbits',f=f,d=d,r=r,q=q,anchored=isanch,values=[x,y,z,w],npair=t)
            if t==1: partial[A].add(B); partial[B].add(A)
            if t!=2: continue
            edges[A].add(B); edges[B].add(A); vals=[x,y,z,w]; assert not certify(vals)
            cnt['zero_edges']+=(not r or not q)
            if r and q: emit('nonzero-edge',f=f,d=d,values=vals)
            if isanch: vals=[tau]+vals; assert not certify(vals); cnt['anchor_edges']+=1
            if best<len(vals) or sample<3: emit('edge',f=f,d=d,values=vals,regular=(q==f*r or r==f*q)); sample+=1
            best=max(best,len(vals))
            for C in edges[A]&edges[B]:
                six=[x,y,z,w,*orbits[C][1:3]]; assert not certify(six); cnt['triangles']+=1; best=max(best,6)
                extra=[t for t in [tau,f,-1/f] if t not in six and t!=0]; emit('six',f=f,values=six,extra=[(str(t),certify(six+[t])) for t in extra]);
                for t in extra:
                    gaps=certify(six+[t]); best7=max(best7,21-len(gaps));
                    if not gaps: emit('SEPTUPLE',f=f,values=six+[t])
        for a,ns in edges.items():
            for b,c in combinations(ns,2):
                if c in partial[b] and isanch:
                    vals=[tau,*orbits[a][1:3],*orbits[b][1:3],*orbits[c][1:3]]; gaps=certify(vals); score=21-len(gaps)
                    if score>best7: best7=score; emit('near',f=f,d=d,values=vals,gaps=gaps)
    emit('curve',f=f,rank=[int(i) for i in rank[:2]],ngen=n,orbits=len(orbits),anchored=anchored,classes=len(classes),best=best,best7=best7,**cnt)
if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('lo',type=int); parser.add_argument('hi',type=int); parser.add_argument('--depth',type=int,default=8); parser.add_argument('--bits',type=int,default=250); parser.add_argument('--effort',type=int,default=0); args=parser.parse_args()
    for b in range(args.lo,args.hi+1):
        for a in range(1,b):
            if gcd(a,b)==1:
                try: search(Q(a,b),args.depth,args.bits,args.effort)
                except Exception as ex: emit('error',f=f'{a}/{b}',error=str(ex)); raise
