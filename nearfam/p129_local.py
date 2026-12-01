from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import json
from cypari2 import Pari

P=Pari()
P.allocatemem(64_000_000,800_000_000,silent=True)
P('t'); k=P('k'); v=P('v'); t=P('t'); prec=12; T=P(f't+O(t^{prec})')
DIR = Path(__file__).resolve().parent
data=json.loads((DIR/'sources/p129_data.json').read_text())
H=sum(P(c)*v**j*k**i for (j,i),c in data['plane'])
pols={name: {x:P(y) for x,y in d.items()} for name,d in json.loads((DIR/'p129_radicals.json').read_text()).items()}


def evaluate(eq,y,point,e=1,reverse=False):
    w=point+(T**e) if point is not None else 1/(T**e)
    if reverse=='infty':
        return subst_mass(eq,{v:w,k:y/(T**e)})
    return subst_mass(eq,{v:w,k:1/y if reverse else y})


def subst_mass(expr, table):
    # Evaluate the polynomial in k by Horner, so t-series may appear in both parameters.
    p=0
    for i in range(int(expr.poldegree(k)), -1, -1):
        p=p*table[k]+P.subst(expr.polcoef(i,k),v,table[v])
    return p


def chart_expr(expr,point,reverse=False):
    if reverse is True:
        deg=expr.poldegree(k)
        return k**deg*P.subst(expr,k,1/k),deg
    if reverse=='infty':
        deg=max(int(expr.polcoef(i,k).poldegree(v))+i for i in range(int(expr.poldegree(k))+1) if expr.polcoef(i,k))
        return sum(expr.polcoef(i,k).polcoef(j,v)*v**(deg-i-j)*k**i for i in range(int(expr.poldegree(k))+1) if expr.polcoef(i,k) for j in range(int(expr.polcoef(i,k).poldegree(v))+1)),-deg
    return expr,0


def lift_simple(Ht,g):
    y=P.Mod(k,g)
    for _ in range(5):
        y-=P.subst(Ht,k,y)/P.subst(Ht.deriv(k),k,y)
    return y


def valuetable(g,fs):
    blocks=[(g,())]
    for f in fs:
        output=[]
        n=int(f.valuation(t))
        f0=f
        for h,prev in blocks:
            for i in range(n,prec):
                coeff=f0.polcoef(i,t)
                gg=P.gcd(h,coeff.lift())
                if gg.poldegree(k)<h.poldegree(k):
                    output.append((h/gg,prev+(i,)))
                    h=gg
                if h.poldegree(k)<=0:
                    break
            else:
                raise ValueError('not enough precision')
        blocks=output
    return Counter({}) if not blocks else [(int(g.poldegree(k)),vals) for g,vals in blocks]


def squarefree_factors(f):
    f=f/f.pollead(k)
    common=P.gcd(f,f.deriv(k)); w=f/common; i=1; output=[]
    while w.poldegree(k)>0:
        y=P.gcd(w,common); z=w/y
        if z.poldegree(k)>0:
            output.append((z,i))
        w=y; common/=y; i+=1
    return list(zip(*output)) if output else [[],[]]


def branch_map(HH,point,reverse,only=None):
    w=point+T
    poly=P.subst(HH,v,w)
    h0=poly.polcoef(0,t)
    sf=squarefree_factors(h0)
    output=Counter()
    def add_lift(Ht,g,e,basek,delta):
        if g.poldegree(k)<=0:
            return
        y=basek + lift_simple(Ht,g)*T**delta
        ts=[y] if reverse is True else []
        for f in pols.values():
            for expr in (f['num'],f['den']):
                ex,off=chart_expr(expr,point,reverse)
                val=P.subst(P.subst(ex,v,point+T**e),k,y)
                if reverse=='infty':
                    val=val*T**(off*e)
                elif reverse and off:
                    val/=y**off
                ts.append(val)
        for n,vs in valuetable(g,ts):
            if reverse is True:
                assert vs[0]>0
                vs=vs[1:]
            output[(e,vs[0]-vs[1],vs[2]-vs[3])]+=n
    for g,degree in [(f,m) for g,m in zip(*sf) for f in (P.factor(g)[0] if m>1 and point.type()!='t_POLMOD' else [g])]:
        if only is not None:
            g=P.gcd(g,only)
        if g.poldegree(k)<=0:
            continue
        if degree==1:
            add_lift(poly,g,1,0,0)
            continue
        if g.poldegree(k)>1:
            print('multiple distinct repeated roots',point,g,flush=True)
            raise ValueError()
        k0=-g.polcoef(0,k)/g.polcoef(1,k)
        H0=P.subst(P.subst(HH,v,point+t),k,k0+k)
        monomials=[(i,j) for i in range(int(H0.poldegree(t))+1) for j in range(int(H0.polcoef(i,t).poldegree(k))+1) if H0.polcoef(i,t).polcoef(j,k)]
        slopes=sorted({F(ii-i,j-jj) for i,j in monomials for ii,jj in monomials if j!=jj and F(ii-i,j-jj)>0})
        for s in slopes:
            f,e=s.numerator,s.denominator
            d=min(i*e+j*f for i,j in monomials)
            lead=[(i,j) for i,j in monomials if i*e+j*f==d]
            if len(lead)<2:
                continue
            Ht=P.subst(P.subst(HH,v,point+T**e),k,k0+T**f*k)/T**d
            sf=squarefree_factors(Ht.polcoef(0,t))
            for g,d in zip(*sf):
                while g.poldegree(k)>0 and not g.polcoef(0,k):
                    g/=k
                if g.poldegree(k)<=0:
                    continue
                if d!=1:
                    print('higher resolution needed',str(point)[:80],str(k0)[:80],s,g,d,flush=True)
                    raise ValueError()
                add_lift(Ht,g,e,k0,f)
    return output


def factors(expr):
    return list(P.factor(expr)[0])


def place(p,deg):
    point=P.Mod(v,p) if p.poldegree(v)>1 else -p.polcoef(0,v)/p.polcoef(1,v)
    H0=P.subst(H,v,point)
    ans=branch_map(H,point,False)
    if H0.poldegree(k)<H.poldegree(k):
        Hrev,_=chart_expr(H,point,True)
        ans+=branch_map(Hrev,point,True,k)
    ans2=Counter({key:n//key[0] for key,n in ans.items()})
    assert all(n%e==0 for (e,a,b),n in ans.items())
    assert sum(e*n for (e,a,b),n in ans2.items())==H.poldegree(k),ans2
    return ans2


def main():
    branch=[0,0,0]
    pset={v,P('2*v-1'),P('2*v+1'),H.pollead(k)}
    for fn in pols.values():
        for f in (fn['den'],fn['norm'].numerator(),fn['norm'].denominator()):
            pset.update(factors(f))
    pset={p/p.pollead(v) for p in pset}
    for p in sorted(pset, key=lambda a:(int(a.poldegree(v)),str(a))):
        deg=int(p.poldegree(v))
        if deg>=7 and all(P.gcd(fn['den'],p).poldegree(v)==0 for fn in pols.values()) and P.gcd(H.pollead(k),p).poldegree(v)==0:
            vals=[1 if P.gcd(fn['norm'].numerator(),p).poldegree(v)==deg else 0 for fn in pols.values()]
            a,b=vals
            assert a+b==1
            branch=[n+deg*r for n,r in zip(branch,[a,b,a^b])]
            print('simple norm zero',deg,vals,flush=True)
            continue
        if deg==9:
            # Here H has only one double root and local discriminant order 2.
            # Its two geometric branches are unramified. Both numerators
            # vanish on all distinct roots, and each denominator has order 1.
            point=P.Mod(v,p)
            HH=P.subst(H,v,point)
            common=P.gcd(HH,HH.deriv(k))
            assert HH.poldegree(k)==5 and common.poldegree(k)==1
            assert not (P.poldisc(H,k)%p**2) and (P.poldisc(H,k)%p**3)
            for fn in pols.values():
                assert not (fn['den']%p) and fn['den']%p**2
                assert P.gcd(P.subst(fn['num'],v,point),HH/common).poldegree(k)==4
                assert fn['norm'].numerator()%p and fn['norm'].denominator()%p
            print('degree-nine apparent pole: all ten valuations vanish',flush=True)
            continue
        out=place(p,deg)
        for j,fn in enumerate(pols.values(),1):
            exps=P.factor(fn['norm'].numerator()),P.factor(fn['norm'].denominator())
            normval=sum(sgn*int(e) for sgn,fac in zip([1,-1],exps) for f,e in zip(*fac) if f/f.pollead(v)==p)
            assert sum(key[j]*n for key,n in out.items())==normval,(p,out,normval)
        for (e,a,b),n in out.items():
            branch=[i+n*deg*(j%2) for i,j in zip(branch,[a,b,a+b])]
        print('place',p,out,'running B',branch,flush=True)
    Hinf,_=chart_expr(H,0,'infty')
    out=branch_map(Hinf,P(0),'infty')
    assert sum(out.values())==5 and not any(e!=1 for e,_,_ in out)
    for (e,a,b),n in out.items():
        branch=[i+n*(j%2) for i,j in zip(branch,[a,b,a+b])]
    print('infty',out,'B',branch,'genera',[7+r//2 for r in branch],'full genus',13+sum(branch)//2,flush=True)


if __name__=='__main__':
    main()
