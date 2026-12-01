from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
from math import prod
import json
from cypari2 import Pari

from census import DIR, check, is_sq
from scout_formulas import sqrtq, regular_fifths

P=Pari()
P.allocatemem(64_000_000,900_000_000,silent=True)
t=P('t'); s=P('s'); x=P('zz')
SQRT=P('q-> {my(w); if(issquare(q,&w),w,"ns")}')


def g(q):
    return P(str(q))


def norm_all(value):
    while value.type()=='t_POLMOD':
        value=value.norm()
    return value


def constant_abs_square_root(v):
    return g(sqrtq(v))


def specialized(f,s0,t0,x0):
    expr=P.liftall(f)
    for var,val in ((t,t0),(s,s0),(x,x0)):
        expr=P.subst(expr,var,val)
    return F(str(expr))


def power_factors(f):
    num,den=f.numerator(),f.denominator()
    factors={}
    for k,q in ((1,num),(-1,den)):
        for p,e in zip(*P.factor(q)) if q.poldegree(x)>0 else ():
            if p.poldegree(x)>0 and int(e)%2:
                p=p/p.pollead(x)
                factors[p]=int(p.poldegree(x))
    if int(num.poldegree(x)-den.poldegree(x)) % 2:
        factors['infinity']=1
    return factors


def branch_check(f,ss,tt):
    z=P.liftall(f)
    lead=ss.pollead(x)
    if lead.type()=='t_INTMOD':
        z*=P.Mod(1,lead.mod())
    coeffs={(i,j):z.polcoef(j,t).polcoef(i,s) for i in range(2) for j in range(2)}
    C=[ij for ij,c in coeffs.items() if ij!=(0,0) and c]
    if len(C)>1:
        return ('quartic', sum(power_factors(norm_all(f)).values()))
    if not C:
        H=coeffs[0,0]
        support=power_factors(H)
        exclude=power_factors(ss*tt)
        b=4*sum(d for p,d in support.items() if p not in exclude)
        return ('rational', b, any(P.issquare(H/k) for k in (1,ss,tt,ss*tt)) if b==0 else False)
    ij,=C
    U,V=coeffs[0,0],coeffs[ij]
    D=(ss**ij[0])*(tt**ij[1])
    norm=U*U-D*V*V
    BB=power_factors(ss*tt)
    G=power_factors(D)
    def facs(F):
        if not F:
            return set()
        return {p/p.pollead(x) for q in (F.numerator(),F.denominator()) if q.poldegree(x)>0 for p in P.factor(q)[0] if p.poldegree(x)>0}
    def val(raw,p):
        if not raw:
            return 10**6
        if p=='infinity':
            return raw.denominator().poldegree(x)-raw.numerator().poldegree(x)
        acc=0
        for v,poly in ((1,raw.numerator()),(-1,raw.denominator())):
            while not (poly%p):
                poly/=p;acc+=v
        return acc
    places={(p,int(p.poldegree(x))) for p in (facs(U)|facs(V)|facs(norm)|set(G)) if p!='infinity'}
    places.add(('infinity',1))
    b=0
    for p,d in places:
        rn=val(norm,p)
        if p in BB and p not in G:
            continue
        if p in G:
            b+=2*d*(rn%2)
            continue
        rv=val(V,p)
        if p=='infinity':
            rv-=D.poldegree(x)//2
        m=min(val(U,p),rv)
        assert rn>=2*m, (p,rn,m)
        b+=2*d*((m%2)+((rn-m)%2))
    def is_quad_square(u,v):
        n=SQRT(u*u-D*v*v)
        if n.type()=='t_STR':
            return False
        return bool(P.issquare((u+n)/2) or P.issquare((u-n)/2))
    other=tt if ij==(1,0) else ss
    identity=not b and (is_quad_square(U,V) or is_quad_square(U/other,V/other))
    return ('quadratic',b,identity)


def regular5_entries(values,rs,I,sign):
    a=[values[i] for i in I]
    M=prod(a); H=sum(a)*(M+1)+2*sum(prod(b) for b in combinations(a,3))
    R=prod(rs[i,j] for i,j in combinations(I,2))
    return (H+2*sign*R)/(M-1)**2


def four_entry(values,rs,I,sign):
    a=[values[i] for i in I]
    M=prod(a); H=sum(a)+2*M
    R=prod(rs[i,j] for i,j in combinations(I,2))
    return H+2*sign*R


def pairs_root(rs,I,sign,vs):
    M=prod(vs[i] for i in I)
    if len(I)==4:
        return {i:(prod(rs[min(i,j),max(i,j)] for j in I if j!=i)+sign*vs[i]*prod(rs[j,k] for j,k in combinations([j for j in I if j!=i],2)))/(M-1) for i in I}
    raise ValueError(I)


def run(xs,i4,i7,kind,support):
    a0,b0,c0,d0=[xs[i] for i in i4]
    p,q=a0*b0,c0*d0
    m=p*q
    r={ (0,1): constant_abs_square_root(1+p), (2,3): constant_abs_square_root(1+q)}
    for pencil in ('product','ratio'):
        rs=r.copy()
        if pencil=='product':
            u=a0*c0
            vs=[x,p/x,u/x,q*x/u]
            ss=1+q*x*x/u; tt=x*x+p*u
            s0=constant_abs_square_root(1+q*a0*a0/u); t0=g(a0)*constant_abs_square_root(1+p*u/(a0*a0))
            rs[0,2]=constant_abs_square_root(1+u); rs[1,3]=constant_abs_square_root(1+m/u)
            is_,it_=(0,3),(1,2)
        else:
            v=a0/c0
            vs=[x,p/x,x/v,q*v/x]
            ss=1+x*x/v; tt=x*x+m*v
            s0=constant_abs_square_root(1+a0*a0/v); t0=g(a0)*constant_abs_square_root(1+m*v/(a0*a0))
            rs[0,3]=constant_abs_square_root(1+q*v); rs[1,2]=constant_abs_square_root(1+p/v)
            is_,it_=(0,2),(1,3)
        smod=s*s-ss
        tmod=P.Mod(1,smod)*(t*t-tt)
        def embed(e):
            return P.Mod(P.Mod(e,smod),tmod)
        vs=list(map(embed,vs))
        rs={ij:embed(e) for ij,e in rs.items()}
        rs[is_]=embed(s)
        rs[it_]=P.Mod(t,tmod)/embed(x)
        assert P.gcd(ss,tt).poldegree(x)==0, (pencil,ss,tt,P.gcd(ss,tt))
        assert all(rs[i,j]**2==1+vs[i]*vs[j] for i,j in rs)
        I=tuple(range(4))
        ids=list(i4)
        for sign in (1,-1):
            ext=regular5_entries(vs,rs,I,sign)
            j=len(vs)
            for i,r0 in pairs_root(rs,I,sign,vs).items():
                assert r0**2==1+vs[i]*ext
                rs[i,j]=r0
            indice=xs.index(specialized(ext,s0,t0,g(a0)))
            ids.append(indice); vs.append(ext)
        rs[4,5]=(vs[0]+vs[1]-vs[2]-vs[3])/(m-1)
        assert rs[4,5]**2==1+vs[4]*vs[5]
        I=tuple(sorted(ids.index(j) for j in support))
        fn=regular5_entries if kind=='R5' else four_entry
        root_opts=[fn(vs,rs,I,sg) for sg in (-1,1)]
        z,=[u for u in root_opts if specialized(u,s0,t0,g(a0))==xs[i7]]
        result=[]
        gates=[]
        for j in range(6):
            if j in I:
                continue
            gate=1+z*vs[j]
            gates.append(gate)
            result.append((ids[j],branch_check(gate,ss,tt)))
            assert specialized(gate,s0,t0,g(a0))==1+xs[i7]*xs[ids[j]]
        if pencil=='ratio' and any(d[0]=='rational' for _,d in result):
            print('    two source quadratics',ss,tt,flush=True)
            for (j,d),gate in zip(result,gates):
                if d[0]=='rational':
                    f=P.liftall(gate)
                    print('    gate',j+1,'function',f,'num',P.factor(f.numerator()),'den',P.factor(f.denominator()),flush=True)
        # Print complete support and summaries; odd Norm places give lower bound on branching.
        print('  ',pencil,kind,tuple(x+1 for x in support), 'gap endpoints and branch counts',[(j+1,d) for j,d in result],'products',[branch_check(prod(gs),ss,tt) for i in range(2,len(gates)+1) for gs in combinations(gates,i)],flush=True)


def main():
    rows=json.loads((DIR/'census.json').read_text())
    for row in rows:
        if len(row['failures'])!=1 or not row['structure']['piezas']:
            continue
        xs=[F(x) for x in row['entries']]
        for i4 in row['structure']['piezas']:
            e1,e2=regular_fifths(*(xs[j] for j in i4))
            if not all(e in xs for e in (e1,e2)):
                print('missing a twin',row['id']); continue
            S=set(i4)|{xs.index(e1),xs.index(e2)}
            i7,=(set(range(7))-S)
            print('record',row['id'],'missing',row['failures'],'marked sextuple',tuple(x+1 for x in sorted(S)), 'outside',i7+1,flush=True)
            for key in ('R5','R4'):
                for B in row['structure'][key]:
                    if i7 in B:
                        run(xs,i4,i7,key,[v for v in B if v!=i7])


if __name__=='__main__':
    main()
