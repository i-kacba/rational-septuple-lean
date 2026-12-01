"""Eliminate regular fifths on the two anchored conics of type 47."""
import json
import sys
from itertools import combinations
from math import prod
from flint import nmod_mpoly_ctx as CT,nmod_poly as Poly,nmod_mat as Mat
from five_surface_plane import fraction,sym
from five_surface_genus import bound,univar
from five_surface_product import gradient
from atlas_busy import controls,EDGES

def model(vals,p,div):
    ctx=CT.get(('k','l','E','G'),p);k,l,E,G=ctx.gens();one=ctx.constant(1);a,b,c,d,e,f,g=vals
    roots=lambda t:[int(u) for u,_ in Poly([-t,0,1],p).roots()]
    r=roots(1+a*b)[0]
    def slopes(x):
        for s in roots(1+a*x):
            for t in roots(1+b*x):yield (t-1)*pow(s-1,-1,p)%p,s,t
    k0,s,t=next((v,s,t) for v,s,t in slopes(c) if (a+b+c+2*a*b*c+2*r*s*t-f)%p==0);l0=next(slopes(d))[0]
    def conic(k):
        den=a*k*k-b;sn=a*k*k-2*a*k+b;tn=den+k*(sn-den)
        return (*fraction(sn*sn-den*den,a*den*den),sn,tn,den)
    cn,cd,sn,tn,z=conic(k);dn,dd,*_=conic(l);fn,fd=fraction((a+b)*cd*z*z+(1+2*a*b)*cn*z*z+2*r*sn*tn*cd,cd*z*z)
    board=[(one*a,one),(one*b,one),(cn,cd),(dn,dd),(E,one),(fn,fd),(G,one)]
    def reg(bs):
        q=sym([board[i] for i in bs],one);return (q[1]-q[5])**2-4*q[0]*(q[0]+q[2]+q[4])
    u,v,h=[reg(inds) for inds in ((0,1,3,4,5),(0,1,2,3,6),(0,2,3,4,6))];pt=(k0,l0,e,g)
    assert all(not q(*pt) for q in (u,v,h))
    if Mat([[int(q.derivative(i)(*pt)) for i in range(4)] for q in (u,v,h)],p).rank()!=3:return
    guards=[z for _,z in board[:4]]+[fd,cn,dn,fn]
    guards.extend(n*v-z*m for (n,z),(m,v) in combinations([board[i] for i in (0,1,2,3,5)],2))
    def clean(q):
        for z in guards:
            while True:
                gg=q.gcd(z)
                if gg.is_constant():break
                q//=gg
        return q
    u,v,h=map(clean,(u,v,h));h=clean(h.resultant(u,2));P0=h;h=clean(h.resultant(v,3))
    ctx2=CT.get(('k','l'),p);H=ctx2.from_dict({ij[:2]:n for ij,n in h.to_dict().items()});gs=H.factor()[1];through=[q for q,m in gs if not q(k0,l0)]
    if len(through)!=1:return
    q=through[0]; grad=[int(q.derivative(i)(k0,l0)) for i in range(2)]
    if not any(grad):return
    def co(poly):
        d=int(poly.degrees()[3]);c=[{} for _ in range(d+1)]
        for (i,j,e,g),v0 in poly.to_dict().items():
            assert not e;c[g][i,j]=v0
        return [ctx2.from_dict(vv) for vv in c]
    c0,c1,c2=co(v);pp=co(P0)
    while len(pp)>2:
        lead=pp.pop();pp=[c2*z for z in pp];pp[-2]-=lead*c0;pp[-1]-=lead*c1
    K,L=pp;common=K.gcd(L);K//=common;L//=common
    def base(z):return ctx2.from_dict({ij[:2]:v for ij,v in z.to_dict().items()})
    numerator=base(fd)*L-base(fn)*K;denominator=base(fd)*L
    assert denominator(k0,l0) and (numerator(k0,l0)-(1+vals[5]*vals[6])*denominator(k0,l0))%p==0
    branch=[]
    for i in (0,1):
        j=1-i;n=int(q.degrees()[i]);coq=q.to_dict()
        lc=Poly([int(coq.get((n,k) if i==0 else (k,n),0)) for k in range(q.degrees()[j]+1)],p)
        rn=univar(q.resultant(numerator,i),j,p);rd=univar(q.resultant(denominator,i),j,p)
        disc=univar(q.resultant(q.derivative(i),i),j,p)
        assert rn and rd and disc
        bad=rd*lc*disc
        while (gg:=rn.gcd(bad)).degree()>0:rn//=gg
        bcount=sum(f.degree() for f,m in rn.factor_squarefree()[1] if m%2)
        branch.append(bcount)
    # A nonconstant projection follows from the quadratic, nonzero-discriminant extensions in E and G.
    return dict(branch=branch,p=p,degree=list(map(int,q.degrees())),point=[k0,l0],gradient=grad,genus=[bound(q,j,p) for j in (0,1)],plane=str(q),multiplicities=[int(m) for z,m in gs if z==q])

def main(stride):
    rows=[(idx,z) for k,idx,_,z in controls() if k==47]
    for idx,c in rows[stride::2]:
        for p in (1009,1013,1019,1021,1031,1033):
            if any(z.denominator%p==0 for z in c):continue
            v=[z.numerator*pow(z.denominator,-1,p)%p for z in c]
            if 0 in v or len(set(v))!=7 or any((1+v[i]*v[j])%p==0 for i,j in EDGES):continue
            ans=model(v,p,0)
            if ans:break
        else:raise ValueError(idx)
        print(json.dumps(dict(id=idx,anchors=list(map(str,c[:2])),**ans)),flush=True)

if __name__=='__main__':main(int(sys.argv[1]))
