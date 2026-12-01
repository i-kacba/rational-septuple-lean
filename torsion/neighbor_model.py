from richelot_graph import *
from math import isqrt

def odd(facs,L,labels=None):
    linears=[f for f in facs if s.degree(f,x)==1];r=-s.Poly(linears[0],x).nth(0);new=[];newtags=[]
    for i,f in enumerate(facs):
        tag=labels[i] if labels else -1
        if f==1:new.append(x);newtags.append(tag);continue
        d=int(s.degree(f,x));g=s.Poly(s.cancel(f.subs(x,r+1/x)*x**d),x);L*=g.LC()
        if g.degree():new.append(g.monic().as_expr());newtags.append(tag)
    ell=sf(F(L));ff=[mon(f.subs(x,x/ell)) for f in new];
    rr=[F(-s.Poly(f,x).nth(0)) for f in ff if s.degree(f,x)==1];q=next(s.Poly(f,x) for f in ff if s.degree(f,x)==2);r0=rr[0];rr=[r-r0 for r in rr];q=s.Poly(q.as_expr().subs(x,x+r0),x);B=F(q.nth(1));C=F(q.nth(0));
    den=lcm(*(r.denominator for r in rr),B.denominator,C.denominator);scale=prod(l**((e+1)//2) for l,e in factors(den).items());rr=[int(r*scale**2) for r in rr];B=int(B*scale**2);C=int(C*scale**4);g=gcd(*rr,B);g=prod(l**min(e//2,val(C,l)//4) for l,e in factors(g).items() if C)
    model=(sorted(r//g**2 for r in rr),B//g**2,C//g**4)
    if labels is None:return model
    tags=[tag for tag,f in zip(newtags,ff) if s.degree(f,x)==1];qt=next(tag for tag,f in zip(newtags,ff) if s.degree(f,x)==2)
    return model,[t for _,t in sorted(zip(rr,tags))],qt

def level1(with_groups=False):
 rr=model(xs[-1]);facs=[x-s.Integer(r) for r in rr]+[s.Integer(1)]
 for idx,groups in enumerate(parts(facs)):
    g=[s.Poly(prod(gr),x,domain=Q) for gr in groups];D=s.det(s.Matrix([[t.nth(i) for i in range(3)] for t in g]));new=[];labels=[];L=1/D
    for i in range(3):
        A,B=g[(i+1)%3],g[(i+2)%3];h=A.diff()*B-B.diff()*A;L*=h.LC();new += [v.monic().as_expr() for v,e in h.factor_list()[1]]
        if h.degree()==1:new.append(s.Integer(1))
        labels+=[i]*(len(new)-len(labels))
    if sum(1 for f in new if s.degree(f,x)<=1)==4:yield (idx,[[facs.index(f) for f in gr] for gr in groups],odd(new,L,labels)) if with_groups else (idx,odd(new,L))

if __name__=='__main__':
 for i,oo in level1():print(i,oo)
