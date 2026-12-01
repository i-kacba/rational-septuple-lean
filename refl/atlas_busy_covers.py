"""Branch counts for the anchored type 26 and 52 curves, certified by exact norms."""
import json
from itertools import combinations,product
from math import prod
from flint import fmpq as Q,fmpq_poly as Poly,nmod_poly as FP
from sympy import primerange
from atlas_busy import controls
from five_surface_search import square_root

def sub(f,x):
    if not isinstance(f,Poly):return x*0+f
    z=x*0
    for q in reversed(f):z=z*x+q
    return z

def fifth(a,b,c,x):
    m=a*b*c*x;S=a+b+c+x;A=(1-m)**2;N=(1+m)*S+2*(a*b*c+(a*b+a*c+b*c)*x);C=S*S-4*(1+(a*b+a*c+b*c)+(a+b+c)*x+m)
    return A,N,C

def sqfree(q):
    return [h for h,_ in q.factor()[1]]

def coeff(f,p):return FP([int(v.p)*pow(int(v.q),-1,p)%p for v in f],p)

def build(kind,vals):
    a,b,c,d,e,f,g=vals;X=Poly([0,1]);one=Poly([1]);A,N,C=fifth(a,b,c,X)
    r=lambda i,j:square_root(1+i*j)
    if kind==26:
        B,L,_=fifth(a,b,d,X);v=2*r(a,b)*r(a,c)*r(b,c);w=2*r(a,b)*r(a,d)*r(b,d)
        roots=[1+t*X for t in (a,b,c,d)];Z=prod(roots[:3]);W=roots[0]*roots[1]*roots[3]
        # Four-character base. The last three functions use numerator representatives.
        def values(z,rs,ev):
            an,nn,bn,ln=[ev(i) for i in (A,N,B,L)]; ff=nn+ev(v)*rs[0]*rs[1]*rs[2];gg=ln+ev(w)*rs[0]*rs[1]*rs[3]
            return [an+ev(d)*ff,bn+ev(c)*gg,an*bn+ff*gg]
        H=A*B;normF=((A+d*N)**2-d*d*v*v*Z)**8;normG=((B+c*L)**2-c*c*w*w*W)**8
        # First take the norm in w, then the norm in z for H+(N+vz)(L+ww').
        h0=H+N*L;h1=v*L
        k0=h0*h0+h1*h1*Z-w*w*W*(N*N+v*v*Z);k1=2*(h0*h1-w*w*W*N*v)
        normH=(k0*k0-k1*k1*Z)**4
        return roots,[normF,normG,normH],values
    roots=[1+t*X for t in (a,b,c)]
    # d+e=2N/A and de=C/A. Thus sqrt(1+de)=sqrt(B)/sqrt(A), where sqrt(A)=1-abcX.
    B=A+C;roots.append(B);A0=1-a*b*c*X
    # Regular fifth on a,b,d,e with denominators multiplied by A^2.
    h=a*b*C;E1=(a+b)*A+2*N;E3=2*a*b*N+(a+b)*C
    Ag=(A-h)**2;Ng=(A+h)*E1+2*A*E3
    qa=a*a*(1+b*c)*roots[1]*roots[2]-(1+a*b)*(1+a*c)*roots[0]
    qb=b*b*(1+a*c)*roots[0]*roots[2]-(1+a*b)*(1+b*c)*roots[1]
    v=2*r(a,b)*qa*qb
    # g=(Ng*A0+v*sqrt(B))/(Ag*A0); multiply by A0 once more to give square denominator.
    base=Ag*A;L=Ng*A;v=v*A0
    def values(z,rs,ev):
        gg=ev(L)+ev(v)*rs[3];den=ev(base);return [den+ev(c)*gg,den+z*gg]
    norms=[((base+t*L)**2-t*t*v*v*B)**8 for t in (c,X)]
    return roots,norms,values

def run(kind,idx,vals):
    roots,norms,fn=build(kind,vals);N=2**len(roots);X=Poly([0,1])
    factors=list({str(h/h.leading_coefficient()):h/h.leading_coefficient() for f in [*roots,*norms] for h in sqfree(f)}.values())
    primes=list(primerange(101,65000));signs=list(product((1,-1),repeat=len(roots))); supports={};disjoint=[]
    def val(h,f):
        n=0
        while f and not f%h:n+=1;f//=h
        return n
    for h in [*sorted(factors,key=lambda g:(g.degree(),str(g))),None]:
        degree=1 if h is None else h.degree(); baseval=[(-r.degree() if h is None else val(h,r)) for r in roots]
        ram=2 if any(v%2 for v in baseval) else 1
        expected=[(-f.degree() if h is None else val(h,f)) for f in norms]
        # Work in an integral local frame at infinity. Each numerator may be multiplied by an even power of the uniformizer.
        offsets=([8]*len(norms) if kind==26 else [24]*len(norms)) if h is None else [0]*len(norms)
        if h is None: expected=[a+b*(N//ram) for a,b in zip(expected,offsets)]
        success=False
        for p in primes:
            try:
                rf=[coeff(f,p) for f in roots];hh=coeff(h,p) if h is not None else None
                if any(f.degree()!=r.degree() for f,r in zip(rf,roots)) or (hh is not None and hh.degree()!=degree):continue
                base=[int(q) for q,m in hh.roots() if m==1] if hh is not None else [None]
                for at in base:
                    leads=[]
                    for r,ordr in zip(rf,baseval):
                        if at is None:l=int(r.leading_coefficient())
                        else:
                            q=r; T=FP([-at,1],p)
                            for _ in range(ordr):q//=T
                            l=int(q(at))
                        if not l or pow(l,(p-1)//2,p)!=1:break
                        leads.append(l)
                    if len(leads)!=len(roots):continue
                    # Evaluate homogeneous numerators in Laurent series via PARI; each root has a prescribed leading sign.
                    from cypari2 import Pari
                    P=Pari();P.allocatemem(12<<20,80<<20,silent=True);t=P('t');prec=52;z=P.Mod(1,p)*t**(-ram) if at is None else P.Mod(at,p)+P.Mod(1,p)*t**ram;z+=P(f'O(t^{prec})')
                    def ev(f):
                        if isinstance(f,Poly):
                            coeffs=coeff(f,p);return sum((int(q)*z**i for i,q in enumerate(coeffs)),z*0)
                        a=Q(f);return P.Mod(int(a.p)*pow(int(a.q),-1,p),p)
                    local=[]
                    for r,m,l in zip(roots,baseval,leads):
                        l0=int(FP([-l,0,1],p).roots()[0][0]);k=m*ram//2
                        unit=ev(r)/(P.Mod(l,p)*t**(2*k));local.append(l0*t**k*unit.sqrt())
                    counts={};totals=[0]*len(norms)
                    for signs0 in signs:
                        fs=fn(z,[s*u for s,u in zip(signs0,local)],ev);orders=[int(f.valuation(t))+off for f,off in zip(fs,offsets)]
                        assert min(orders)>=0
                        totals=[i+j for i,j in zip(totals,orders)];mask=sum((v%2)<<i for i,v in enumerate(orders));counts[mask]=counts.get(mask,0)+1
                    if totals!=[v*ram for v in expected]:continue
                    assert all(v%ram==0 for v in counts.values()); disjoint.append(dict(degree=degree,p=p,root=at,counts={m:n//ram for m,n in counts.items()}));success=True;break
            except (ZeroDivisionError,ValueError):continue
            if success:break
        if not success:raise ValueError((idx,str(h),expected))
    pbase=sum((1 if h is None else h.degree()) for h in [*factors,None] if any((r.degree() if h is None else val(h,r))%2 for r in roots))
    # All four characters have an individual odd finite branch, verified combinatorially.
    basis={}
    for h in [*factors,None]:
        m=sum(((r.degree() if h is None else val(h,r))%2)<<i for i,r in enumerate(roots))
        while m and m.bit_length() in basis:m^=basis[m.bit_length()]
        if m:basis[m.bit_length()]=m
    assert len(basis)==len(roots)
    gbase=1-N+N*pbase//4;stages=[]
    for k in (len(norms)-1,len(norms)):
        b={};branch=0
        for rec in disjoint:
            for m,count in rec['counts'].items():
                v=m&((1<<k)-1)
                if v:branch+=rec['degree']*count
                while v and v.bit_length() in b:v^=b[v.bit_length()]
                if v:b[v.bit_length()]=v
        assert len(b)==k,(idx,k,b)
        d=2**k;gen=1+d*(gbase-1)+d*branch//4;stages.append(dict(degree=d,branch=branch,genus=gen))
    print(json.dumps(dict(type=kind,id=idx,anchors=list(map(str,vals[:3])),base_genus=gbase,near=stages[0],complete=stages[1],places=disjoint)),flush=True)

if __name__=='__main__':
    import sys
    for k,i,_,x in controls():
        if k==int(sys.argv[1]):run(k,i,list(map(lambda z:Q(str(z)),x)))
