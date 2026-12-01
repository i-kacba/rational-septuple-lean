from richelot_graph import parts
from selmer import *
from itertools import combinations
from time import monotonic
import sympy as sy
import sys
p=Pari(256*1024**2);x=p('x');rr=model(xs[-1]);initial=xs[-1];S=[-1]+sorted({2,*(pp for i,j in combinations(rr,2) for pp in factors(i-j))});G=BinarySpace()

def physical(v):
 x0=-1/initial;tail=[a for a in xs if a!=initial];L=initial*prod(1+a*x0 for a in tail);ell=sf(L);beta=[-ell*a/(1+a*x0) for a in tail];b0=beta[0];beta=[b-b0 for b in beta];den=lcm(*(b.denominator for b in beta));scale=prod(l**((e+1)//2) for l,e in factors(den).items());rt=[int(b*scale**2) for b in beta];g=prod(l**(e//2) for l,e in factors(gcd(*rt)).items());return (ell/(v-x0)-b0)*F(scale,g)**2

def bit(v):
    v=F(v);assert v; n=v.numerator*v.denominator;out=int(n<0);n=abs(n)
    for j,p0 in enumerate(S[1:],1):
        while n%p0==0:n//=p0;out^=1<<j
    assert isqrt(n)**2==n,(v,n)
    return out

def pack(V):return sum(bit(v)<<(len(S)*i) for i,v in enumerate(V[:4]))
def evalsingle(u):
 c=[F(u-r if u!=r else prod(r-q for q in rr if q!=r)) for r in rr];return pack(c)
for r in rr:G.add(evalsingle(r))
G.add(evalsingle(physical(F(0))));print('baseline rank lower',len(G)-4,flush=True)

def reduce_curve(f):
    D=p.denominator(f,1);_f=f*D*D
    # GP out-parameters report the exact two coordinate transformations.
    p('dsfirst=0;dssecond=0'); p('dsorig='+str(_f));red=p('dsmin=hyperellminimalmodel(dsorig,&dsfirst);dsred=hyperellred(dsmin,&dssecond);dsred');M1=p('dsfirst')[1];M2=p('dssecond')[1];return red,M1*M2

def scan(fac,z,L,groups,height):
    ff=L*prod(z);red,M=reduce_curve(ff);t=time=monotonic();queries=p.hyperellratpoints(red,height);print('partition',groups,'model degrees',[p.poldegree(r) if r else -1 for r in red],'points',len(queries),'sec',round(monotonic()-t,2),flush=True)
    for QQ in queries:
        a=QQ[0];den=M[1,0]*a+M[1,1]
        if not den:continue
        old=(M[0,0]*a+M[0,1])/den
        ev=[p.subst(v,x,old) for v in z]
        if not all(ev):continue
        H=fac[0]*ev[0]+fac[1]*ev[1];lead=p.pollead(H)
        if p.poldegree(H)!=2 or not lead:continue
        vals=[F(str(p.subst(H,x,r)/lead)) for r in rr]
        if not all(vals):continue
        gv=pack(vals);oldrank=len(G);G.add(gv)
        if oldrank<len(G):print('NEW independent',len(G)-4,'z',old,'divisor',H/lead,'class',hex(gv),flush=True)

def main(height):
 objs=[x-r for r in rr]+[p(1)]
 # Pair partitions from the six labels, including infinity as the final factor 1.
 for i in range(1,6):
  for j in combinations(sorted(set(range(1,6))-{i}),2):
    k=sorted(set(range(1,6))-{i}-set(j));
    if j[0]>k[0]:continue
    groups=[(0,i),j,k];A=[objs[aa]*objs[bb] for aa,bb in groups];delta=p.matdet(p.matrix(3,3,[p.polcoef(f,j) for f in A for j in range(3)]));HH=[p.deriv(A[(i+1)%3])*A[(i+2)%3]-p.deriv(A[(i+2)%3])*A[(i+1)%3] for i in range(3)];scan(A,HH,1/delta,groups,height)
if __name__=='__main__':main(int(sys.argv[1]))
