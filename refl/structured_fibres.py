"""Search the regular-chain quotient and the exceptional reflection tau=0."""
import sys
from math import gcd
from itertools import combinations
from mw_search import p,Q,sq,sqrtq,certify,emit
T=p('x')
def regular(a,b,height):
    f=Q(a,b); D=1+f*f; Dp=p(str(D)); fp=p(str(f)); poly=p(1)
    for i in range(3): poly*=Dp-fp**(2*i)*T*T
    den=poly.denominator(); P=(poly*den*den); hits=set(); chains=[]
    for pt in p.hyperellratpoints(P,height):
        r=abs(Q(str(pt[0])));
        if not r or r in hits: continue
        if not all(sq(D-f**(2*i)*r*r) for i in range(3)): continue
        hits.add(r);A=[sqrtq(D-f**(2*i)*r*r) for i in range(3)]
        def orbit(t,u,v): return [(f*(2-t*t)+e*u*v)/(1-f*f) for e in (-1,1)]
        tau=2*f/(1-f*f); xs=[tau,*orbit(r,A[0],A[1]),*orbit(f*r,A[1],A[2])];
        if not all(xs) or len(set(xs))!=5: continue
        g=certify(xs); assert len(g) in (0,4); extra=sq(D-f**6*r*r)
        emit('regular-pair',f=f,r=r,values=xs,failed=g,third=extra)
        if extra:
            seven=xs+orbit(f*f*r,A[2],sqrtq(D-f**6*r*r));
            if len(set(seven))==7 and all(seven): emit('regular-chain',f=f,values=seven,failed=certify(seven))
    emit('regular-fibre',f=f,hits=len(hits))
def signed(a,b,height):
    u=Q(2*a*b,a*a+b*b); m=u.numerator; n=u.denominator; poly=(int(m)*(1+T*T)**2)**2-(4*int(n)*T*(T*T-1))**2; vs=set()
    for pt in p.hyperellratpoints(poly,height):
        t=Q(str(pt[0])); v=abs(4*t*(t*t-1)/(u*(1+t*t)**2))
        if v and v!=u: vs.add(v)
    def mates(v,w): return sq(1+v*w) and sq(1-v*w)
    for v in vs: assert not certify([u,-u,v,-v])
    for v,w in combinations(vs,2):
        if mates(v,w):
            xs=[u,-u,v,-v,w,-w]; assert not certify(xs);emit('signed-six',values=xs)
    emit('signed-fibre',u=u,orbits=len(vs),examples=list(vs)[:6])
if __name__=='__main__':
    op=sys.argv[1]; lo,hi,height=map(int,sys.argv[2:]);
    for b in range(lo,hi+1):
        for a in range(1,b):
            if gcd(a,b)==1:
                if op=='regular': regular(a,b,height)
                elif op=='signed': signed(a,b,height)
