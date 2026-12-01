"""Signed chart on the two surfaces containing a regular four and its nonzero regular fifth."""
import json
import sys
from itertools import combinations
from math import prod
from cypari2 import Pari
from flint import fmpz_mpoly as Poly, fmpz_mpoly_ctx as Context


def quad(A,x):
    S=sum(x); P=prod(x)/A**2
    return ((1-P)**2,-2*((1+P)*S+2*sum(prod(b) for b in combinations(x,3))/A),
            S*S-4*(A+sum(a*b for a,b in combinations(x,2))+P*A))


def build(which,value):
    p=Pari();p.default('nbthreads',1);p.allocatemem(128<<20,1100<<20,silent=True)
    p('rt(z)={my(n,d);if(!issquare(numerator(z),&n)||!issquare(denominator(z),&d),return([]));n/d}')
    x,y=p('x'),p('y')
    mapping={'a':[p(value),x,y],'r':[x,p(value),y],'k':[x,y,p(value)]}
    a,r,k=mapping[which]
    P=r*r-1
    t=(k*k+P-2*a*k)/(k*k-P)
    s=r*t+a+k*(t-1)
    A=a*a
    assert A==r*r+s*s+t*t-2*r*s*t-1
    B,C,D=r*r-1,s*s-1,t*t-1
    aa,bb,cc=quad(A,[A,B,C,D])
    assert cc==0
    E=-bb/aa
    reg0=A+B+E+2*B*E
    delta=4*(1+B)*(1+E)*(A+B*E)
    h=p('rt')(delta)
    assert h.type()!='t_VEC',('nonsquare fourth',which,value)
    assert h*h==delta
    ctx=Context.get(('x','y'))
    for sign in (-1,1):
        F=reg0+sign*h
        arrays={ '560,567,595,607,613':([A,C,D,F],[B,C,E,F]),
                 '560,567,595,600,609':([A,B,C,F],[A,D,E,F])}
        for key,(parent,other) in arrays.items():
            u,v,w=quad(A,parent); d,e,f=quad(A,other)
            norm=(u*f-d*w)**2-(u*e-d*v)*(v*f-e*w)
            raw=Poly(str(norm.numerator()),ctx)
            pieces=[]
            for g,m in raw.factor()[1]:
                gp=p(str(g)); labels=[A,B,C,D,E,F]
                guards=[A,*labels,*[i-j for i,j in combinations(labels,2)],*[A+i*j for i,j in combinations(labels,2)]]
                reason=next((str(idx) for idx,z in enumerate(guards) if not Poly(str(z.numerator()),ctx)%g),None)
                pieces.append(dict(f=str(g),m=int(m),deg=list(map(int,g.degrees())),guard=reason))
            print(json.dumps(dict(row=key,axis=which,value=value,sign=sign,factors=pieces)),flush=True)


if __name__=='__main__':build(sys.argv[1],int(sys.argv[2]))
