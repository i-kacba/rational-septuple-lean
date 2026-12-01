"""Exact signed S3 model, square-class divisors and AS039 controls."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import json

from cypari2 import Pari
from flint import fmpq, fmpq_poly


P = Pari()
P.default('nbthreads',1)
P.allocatemem(48<<20,800<<20,silent=True)
x = P('x')
Y = P.varhigher('asY',x)
h = P.varlower('asH',x)
R0, H0 = '703/7888', '-35/23'
LABELS = ('a','b','c','d+','d-','e','f+','f-')
EXPECTED = ('-3143525/307632','-692714880/72719353','-49300/6279','-298207/93840',
            '-488988/303485','24955/307632','616473/6349840')


def square_root(q):
    q=Fraction(q)
    if q<0:
        return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return Fraction(a,b) if a*a==q.numerator and b*b==q.denominator else None


def source(r,eta):
    U = eta**2+3
    V = (eta**2-1)*(eta**2-9)
    W = 4*V*r*r+U*U
    a = -eta*W/(r*U*V)
    b = -r*(r*r-1)*U*V/(eta*W)
    c = U*(16*V*V*r*r-U**4)/(16*eta*r*V*W)
    s = U*U/(4*r*V)
    y = (eta**4-9)/V
    z = (4*V*r*r-U*U)/(16*eta*r*U)
    e = -4*eta*r*U*(eta*eta-5)*(5*eta*eta-9)/(V*W)
    X = -(2*(3*eta**4-14*eta*eta+27)*r*r-U*U)/W
    K = 4*eta*W
    F = K*K-(r*r-1)*U*U*(16*V*V*r*r-U**4)
    return (a,b,c,e,s,y,z,X),F,K


def octad(r,data,t,both=True):
    a,b,c,e,s,y,z,X = data
    D=a+b+c+2*a*b*c
    d0,d1=D+2*r*s*t,D-2*r*s*t
    def fifth(d,tr):
        rho=d*(b*s-r*tr)+z*(b*s+r*tr)
        prod=y*X*rho*r*(r*s+a*tr)*(b*s+r*tr)
        m=e*a*b*d
        return ((e+a+b+d)*(m+1)+2*e*a*b+2*(e*a+e*b+a*b)*d+2*prod)/(m-1)**2
    retained=(a,b,c,d0,d1,e,fifth(d0,t))
    return (*retained,fifth(d1,-t)) if both else retained


def radicands(entries):
    return {f'{LABELS[i]},{LABELS[j]}':1+a*b
            for (i,a),(j,b) in combinations(enumerate(entries),2)}


def audit():
    r,eta=P(R0),P(H0)
    data,F,K=source(r,eta)
    assert F/K**2==P('24649/103684')
    results={}
    for sign in (-1,1):
        t=P(sign)*157/322
        vals=tuple(Fraction(str(q)) for q in octad(r,data,t))
        roots={k:(str(q),str(root) if (root:=square_root(q)) is not None else None)
               for k,q in radicands(vals).items()}
        actual={k:q for k,(q,root) in roots.items() if root is None and 'f-' not in k}
        agrees=sorted(vals[:-1])==sorted(map(Fraction,EXPECTED))
        results[str(sign)]=dict(entries=list(map(str,vals)),t=str(t),T=str(t*K),
                                all_edges=roots,septad_failures=actual,matches_catalogue=agrees)
        print(sign,agrees,sum(root is not None for _,root in roots.values()),actual,flush=True)
    assert sum(r['matches_catalogue'] for r in results.values())==1
    match=next(r for r in results.values() if r['matches_catalogue'])
    assert match['septad_failures']=={'c,f+':'52198263049/688695049'}
    return results


def poly(f):
    n=int(f.poldegree(x)) if f else -1
    return fmpq_poly([fmpq(str(f.polcoef(i,x))) for i in range(n+1)])


def quad_coeffs(f):
    ff=f.lift()
    a=ff.subst(Y,0)
    b=ff.subst(Y,1)-a
    assert ff==a+b*Y
    na,da=poly(a.numerator()),poly(a.denominator())
    nb,db=poly(b.numerator()),poly(b.denominator())
    den=da*db//da.gcd(db)
    first,second=na*(den//da),nb*(den//db)
    g=first.gcd(second).gcd(den)
    assert g
    return first//g,second//g,den//g


def order(f,q):
    if not f:
        return 10**9
    n=0
    while not f%q:
        f//=q
        n+=1
    return n


def coefficients(f):
    return [str(a) for a in f.coeffs()]


def branches_at(P0,g,q):
    a,b,d=g
    vd=order(d,q)
    va,vb=order(a,q),order(b,q)
    if not P0%q:
        return {'ramified':min(2*va,2*vb+1)-2*vd}
    v=min(va,vb)
    assert v<10**9
    a,b=a//q**v,b//q**v
    N=a*a-b*b*P0
    n=order(N,q)
    if not n:
        return {'both':v-vd}
    # Exactly one sheet has the zero. Its coordinate is Y = -a/b mod q.
    assert b%q
    g,inv,_=b.xgcd(q)
    assert g.degree()==0
    residue=(-a*inv/g[0])%q
    return {'split':(v-vd,v+n-vd,coefficients(residue))}


def at_infinity(F,gs):
    # Transform x -> 1/x and Y -> x^ceil(deg(F)/2) Y. This gives a
    # smooth local quadratic chart even for an odd-degree model.
    m=(F.degree()+1)//2
    def reverse(f,n):
        return fmpq_poly([f[n-i] if 0<=n-i<=f.degree() else 0 for i in range(n+1)])
    G=reverse(F,2*m)
    fs=[]
    for a,b,d in gs:
        u=max(a.degree(),b.degree()+m,d.degree())
        fs.append((reverse(a,u),reverse(b,u-m),reverse(d,u)))
    return G,fs


def local_counts(aa,bb):
    def odd(v):
        if 'split' in v:
            o1,o2,s=v['split']
            if o1%2==o2%2:
                return o1%2*2,None
            # A selector for the exceptional sheet and whether it is odd.
            return 1,(s,o2%2)
        if 'ramified' in v:
            return v['ramified']%2,None
        return v['both']%2*2,None
    a,s=odd(aa)
    b,t=odd(bb)
    if s and t:
        same=s[0]==t[0]
        both=int(same==(s[1]==t[1]))
    elif 'ramified' in aa:
        both=a*b
    else:
        both=min(a,b)
    return a,b,a+b-2*both,both


def squarefree_model(F,aa,bb):
    S=fmpq_poly([1]); H=fmpq_poly([1]); q0,factors=F.factor()
    for g,e in factors:
        S*=g**(e%2)
        H*=g**(e//2)
    S*=q0
    assert F==H*H*S
    return S,tuple((a,b*H,d) for a,b,d in (aa,bb))


def curve(name,r,eta):
    data,F,K=source(r,eta)
    assert F and int(F.poldegree(x))>=0
    field=P.Mod(Y,Y**2-F)
    entries=octad(r,data,field/K,both=False)
    A=1+entries[4]*entries[6]
    B=1+entries[2]*entries[6]
    T=poly(F)
    Qs=tuple(map(quad_coeffs,(A,B)))
    print(name,'raw degrees',T.degree(),[[q.degree() for q in g] for g in Qs],flush=True)
    T, Qs = squarefree_model(T,*Qs)
    if T.degree()==0:
        return dict(name=name,status='constant square class',base=coefficients(T))
    polys={}
    for f in [T,*[f for a,b,d in Qs for f in (a*a-b*b*T,d)]]:
        assert f
        for g,_ in f.factor()[1]:
            polys[tuple(coefficients(g))]=g
    n=[0,0,0,0]; places=[]
    def record(label,G,fs,q,d):
        aa,bb=(branches_at(G,f,q) for f in fs)
        count=local_counts(aa,bb)
        for i,k in enumerate(count):
            n[i]+=d*k
        if any(count):
            places.append(dict(place=label,degree=d,A=aa,B=bb,odd=count))
    for label,q in polys.items():
        record(list(label),T,Qs,q,q.degree())
    G,fs=at_infinity(T,Qs)
    record('infinity',G,fs,fmpq_poly([0,1]),1)
    g0=(T.degree()-1)//2
    ga,gb,gab=[2*g0-1+k//2 for k in n[:3]]
    connected=all(k>0 for k in n[:3])
    total=dict(base=g0,A=ga,B=gb,AB=gab,both=ga+gb+gab-2*g0 if connected else None,
               last_branch_above_A=2*(n[1]-n[3]) if connected else None)
    print(name,'odd',n,'genera',total,flush=True)
    return dict(name=name,status='complete',base=coefficients(T),functions=[list(map(coefficients,g)) for g in Qs],
                counts=dict(A=n[0],B=n[1],AB=n[2],common=n[3]),genera=total,places=places)


def as_ratio(f,context):
    gens=dict(zip((str(x),str(h)),context.gens()))
    one=context.constant(1)

    def convert(z):
        if not z:
            return context.constant(0),one
        kind=z.type()
        if kind in ('t_INT','t_FRAC'):
            return context.constant(fmpq(str(z))),one
        if kind=='t_RFRAC':
            a,b=convert(z.numerator())
            c,d=convert(z.denominator())
            return reduce_frac(a*d,b*c)
        v=z.variable()
        t=gens[str(v)]
        a,b=context.constant(0),one
        for i in reversed(range(int(z.poldegree(v))+1)):
            c,d=convert(z.polcoef(i,v))
            g=b.gcd(d); bd,dd=b//g,d//g
            a,b=a*t*dd+c*bd,b*dd
        return reduce_frac(a,b)

    return convert(f)


def reduce_frac(a,b):
    d=a.gcd(b)
    return a//d,b//d


def generic():
    from flint import fmpq_mpoly_ctx

    data,F,K=source(x,h)
    ctx=fmpq_mpoly_ctx.get(('r','eta'))
    S,sd=as_ratio(F,ctx)
    assert sd.is_constant()
    S=S/sd.leading_coefficient()
    print('generic quartic',S.degrees(),flush=True)
    field=P.Mod(Y,Y**2-F)
    t=field/K
    entries=octad(x,data,t,both=False)
    a,b,c,dp,dm,e,_=entries
    _,_,_,_,s,y,z,X=data
    U,V=h*h+3,(h*h-1)*(h*h-9)
    W=4*V*x*x+U*U
    k=(8*V*V*x*x-U**2*(3*h**4-14*h*h+27))/(2*V*W)
    roots={(0,1):x,(0,2):s,(1,2):t,(3,4):z,(0,5):y,(1,5):X,(2,5):k}
    for j,d,sign in ((3,dp,1),(4,dm,-1)):
        roots[0,j]=x*s+sign*a*t
        roots[1,j]=b*s+sign*x*t
        roots[2,j]=s*t+sign*c*x
        roots[j,5]=d*(b*s-sign*x*t)+z*(b*s+sign*x*t)
    assert len(roots)==15
    assert all(1+entries[i]*entries[j]==aij*aij for (i,j),aij in roots.items())
    results=[]
    for label,e in zip(('A','B'),(entries[4],entries[2])):
        f=(1+e*entries[6]).lift()
        a=f.subst(Y,0); b=f.subst(Y,1)-a
        assert a+b*Y==f
        a0,ad=as_ratio(a,ctx); b0,bd=as_ratio(b,ctx)
        den=ad*bd//ad.gcd(bd)
        a,b=a0*(den//ad),b0*(den//bd)
        g=a.gcd(b).gcd(den)
        a,b,den=a//g,b//g,den//g
        norm=a*a-b*b*S
        factors=norm.factor()[1]
        desc=[(list(map(int,p.degrees())),str(p),int(m)) for p,m in factors]
        print(label,[list(map(int,t.degrees())) for t in (a,b,den)],[(d,m) for d,_,m in desc],flush=True)
        results.append(dict(label=label,functions=list(map(str,(a,b,den))),norm=desc))
    return dict(base=str(S),radicands=results)


def section():
    n=9*x**12-302*x**10+5887*x**8-24292*x**6+52983*x**4-24462*x*x+6561
    d=(x*x-1)*(x*x-9)*(9*x**8+748*x**6-7962*x**4+6732*x*x+729)
    r=n/d
    data,G,K=source(r,x)
    _,F,K0=source(h,x)
    T0=K0.subst(h,1)
    T1=F.deriv(h).subst(h,1)/(2*T0)
    T2=(F.deriv(h).deriv(h).subst(h,1)/2-T1**2)/(2*T0)
    T=T0+T1*(r-1)+T2*(r-1)**2
    assert T*T==G
    here=r.subst(x,P(H0))
    assert here!=P(R0)
    both=[]
    for sign in (-1,1):
        o=octad(r,data,sign*T/K,both=False)
        aa,bb=1+o[4]*o[6],1+o[2]*o[6]
        info=[]; factors=[]
        for f in (aa,bb):
            a,b=poly(f.numerator()),poly(f.denominator())
            nd=a*b
            fa=nd.factor()[1]
            odd={tuple(coefficients(g)):g.degree() for g,m in fa if m%2}
            if nd.degree()%2:
                odd['infinity']=1
            info.append(dict(degrees=[a.degree(),b.degree()],odd=sum(odd.values()),
                             factors=[list(k) if isinstance(k,tuple) else k for k in odd]))
            factors.append(odd)
        ge=[(v['odd']-2)//2 for v in info]
        sym=factors[0].keys()^factors[1].keys()
        ge.append((sum((factors[0]|factors[1])[q] for q in sym)-2)//2)
        ans=dict(sign=sign,classes=info,common=sum(factors[0][q] for q in factors[0].keys()&factors[1].keys()),
                 genera=ge,combined=sum(ge))
        print('section',sign,[v['odd'] for v in info],ans['common'],ge,sum(ge),flush=True)
        both.append(ans)
    return dict(r_at_AS039_eta=str(here),sheets=both)


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('mode',choices=('audit','eta','r','line','generic','section'))
    args=args.parse_args()
    if args.mode=='audit':
        ans=audit()
    elif args.mode=='generic':
        ans=generic()
    elif args.mode=='section':
        ans=section()
    elif args.mode=='eta':
        ans=curve('eta='+H0,x,P(H0))
    elif args.mode=='r':
        ans=curve('r='+R0,P(R0),x)
    else:
        ans=curve('eta=eta0+r-r0',x,P(H0)+x-P(R0))
    Path(f'as039_{args.mode}.json').write_text(json.dumps(ans,indent=1)+'\n')


if __name__=='__main__':
    main()
