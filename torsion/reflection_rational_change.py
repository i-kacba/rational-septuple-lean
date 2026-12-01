"""Residual curves on the rational bisection w^2=m^2-5."""
from itertools import combinations
from math import gcd
from reflection_surface import p, z as t, squareclass
from sys import argv

m=(t+5/t)/2; w=(t-5/t)/2
s=4*m*(1-m*m)/(1+m*m)**2; z=s*s; k=(1-6*m*m+m**4)/(1+m*m)**2
A=(1+m*m)**2
xw=(m*m-1)*(m*m+4)/A
yw=w*(m*m-1)*(m*m-4)/(1+m*m)**3
E=p.ellinit([0,-1,0,-z,z]); G=p([xw,yw]); P=p([0,s]); assert p.ellisoncurve(E,G)
S=p([1,0])

def pol(q):
    return q/p.pollead(q)

def branch(q):
    return int(p.poldegree(q))+(int(p.poldegree(q))%2)

def norm_pair(u,v):
    # drop (1-z)=k^2
    a,b=map(squareclass,(1-u-v+u*v/z,1-u*v/z))
    aa,bb=pol(a),pol(b); shared=p.gcd(aa,bb)
    union=int(p.poldegree(aa*bb/shared)) + max(int(p.poldegree(h))%2 for h in (aa,bb))
    return (branch(aa)-2)//2,(branch(bb)-2)//2,union-3

def run(amax,bmax):
    sections={}
    for a in range(1,amax+1,2):
        for b in range(-bmax,bmax+1):
            if (a,b)==(1,0):continue
            H=p.elladd(E,p.ellmul(E,P,a),p.ellmul(E,G,2*b));sections[a,b]=H[0]
    out=[]
    for (i,u),(j,v) in combinations(sections.items(),2):
        # Simultaneous conjugation b -> -b preserves all genera.
        if (i,j)>tuple(sorted(((i[0],-i[1]),(j[0],-j[1])))): continue
        ans=norm_pair(u,v);out.append((ans,i,j));print(i,j,*ans,flush=True)
    print('number',len(out),'min quotient',min(min(q[:2]) for q,i,j in out), 'min simultaneous',min((q[2],q[:2],i,j) for q,i,j in out))

if __name__=='__main__':run(int(argv[1]),int(argv[2]))
