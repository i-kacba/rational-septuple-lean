"""Eliminate a forced seventh from a rational chart of the Piezas sextuple modulo common sign."""
from four_dyadic_model import *
from exceptional_marks import atom
from flint import fmpq_mpoly_ctx,fmpq
from collections import Counter
import sys
def tuples(k):
    R4,R5,_,_=atom(ALL_MARKS[0]);core={tuple(sorted((*a,7))) for a in R4}|R5
    reg={tuple(sorted((*b,7))) if len(b)==4 else b for kind,b in equations(k) if kind=='R'}
    return sorted(core),sorted(reg-core)
def choices(k):
    core,extra=tuples(k);out=[]
    for i,b in enumerate(extra):
        if 0 not in b:continue
        u=set(b)-{0}
        for c in core:
            if u<set(c):out.append(('sibling',i,next(iter(set(c)-u))))
    for i,j in combinations(range(len(extra)),2):
        a,b=map(set,(extra[i],extra[j]));share=a&b
        if len(share)==4 and {0,7}<=share:out.append(('linear',i,j))
    return out
def make_chart(at=None):
    rr=fmpq_mpoly_ctx.get(('h','k','r'));h,k,r=rr.gens()
    if at is not None:r=rr.constant(at)
    # Q_i, L with x_i=Q_i/sqrt(D), D=Q3*L. Build the coordinates with a common scalar.
    s=sp.symbols('h k r');H,K,R=s;P=R**2-1;Q=(2*R-1)/(R-1)**2;M=P*Q;T=(K+Q)*(1+P*K);J=H**2-T;N=T*M-H**2;L=K*J
    A=( (1+M+2*Q)*(N+P*L)+(1+M+2*P)*(K*N+Q*J))/(1-M)**2
    diff=H*(J+N)/(M-1);res=[sp.cancel(a) for a in [A+diff,A-diff,N,P*L,K*N,Q*J,L]]
    den=sp.lcm([sp.denom(a) for a in res]);pols=[]
    for f in res:
        coeffs=sp.Poly(sp.cancel(f*den),*s).terms()
        assert all(c.is_Integer for _,c in coeffs)
        out=rr.from_dict({m:int(c) for m,c in coeffs})
        pols.append(out if at is None else out.subs({'r':at}))
    X=[rr.constant(0),*pols[:-1],rr.constant(0)];D=X[3]*pols[-1];return rr,X,D
def ABC(B,X,D):
    vs=[X[i] for i in B if i not in (0,7)];E=[1]+[sum(prod(v) for v in combinations(vs,i)) for i in range(1,5)]
    if 7 in B:
        co=[D,D*2*E[1]-4*(D*E[1]+E[3]),D*E[1]**2-4*(D*D+D*E[2]+E[4])]
    else:
        a=D*D-E[4];b=D*D*E[1]-(prod(vs) if len(vs)==5 else 0);co=[a*a,2*a*b-4*D**3*(D*E[1]+E[3]),b*b-4*D**3*(D**2+D*E[2]+E[4])]
    if 0 not in B:return [D*0,D*0,co[-1]]
    return co
def frac(n,d):
    g=n.gcd(d);return n//g,d//g
def additional_dkms_condition(k,X,D):
    for ident in k:
        mark=ALL_MARKS[ident]
        if mark[0]!='D':continue
        _,spare,exterior=mark
        base=sorted(set(range(7))-{spare,*exterior})
        if 0 in base:continue
        a,b,c=(D+X[i]*X[j] for i,j in combinations(base,2))
        return (a*b+a*c+b*c)**2-4*a*b*c*(a+b+c)

def quadratic_spare(abc,X,D,extra=None):
    # Each active equation is quadratic in the same scaled seventh entry.
    # Divide its content only on the ordinary board. Board-only equations
    # keep their full zero set there.
    guards=[D,*X[1:7],*[a-b for a,b in combinations(X[1:7],2)],*[D+a*b for a,b in combinations(X[1:7],2)]]
    active=[];conditions=[]
    for a,b,c in abc:
        if not (a or b):
            conditions.append(c);continue
        content=a.gcd(b).gcd(c)
        for f,e in content.factor()[1]:
            if any(not g%f for g in guards):
                T=f**e;a,b,c=a//T,b//T,c//T
        active.append((a,b,c))
    for (a,b,c),(e,f,g) in combinations(active,2):
        conditions.append((a*g-c*e)**2-(a*f-b*e)*(b*g-c*f))
    if len(active)==3:
        (a,b,c),(d,e,f),(g,h,i)=active
        conditions.append(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
    if extra is not None:conditions.append(extra)
    sides=[]
    for cond in sorted((p for p in conditions if p),key=lambda p:(sum(p.degrees()),len(p.to_dict()))):
        side=[f for f,e in cond.factor()[1] if all(g%f for g in guards)]
        if side and not any(f==g for f in side for prev in sides for g in prev):
            sides.append(side)
        if len(sides)==2:return ('quadratic',0,0),None,None,sides
    raise ArithmeticError("no independent pair of spare conditions")
def make(k,X,D):
    core,ext=tuples(k);abc=[ABC(b,X,D) for b in ext];opts=[]
    for c in choices(k):
        how,i,j=c
        if how=='sibling':
            a,b,_=abc[i];n,d=frac(-b-a*X[j],a);other=[abc[t] for t in range(3) if t!=i]
        else:
            u,v=set(ext[i]),set(ext[j]);A,B=sorted((u&v)-{0,7});l=next(iter(u-v));m=next(iter(v-u));n,d=frac(D*(X[l]+X[m]-2*(X[A]+X[B])),2*(D+2*X[A]*X[B]));other=[abc[t] for t in range(3) if t!=j]
        if not d:continue
        opts.append((sum(map(sum,[n.degrees(),d.degrees()])),c,n,d,other))
    for _,choice,n,d,eqs in sorted(opts,key=lambda x:(x[0],x[1])):
        guard=[D,d,n,*X[1:7],*[a-b for a,b in combinations(X[1:7],2)],*[D+a*b for a,b in combinations(X[1:7],2)],*[n-z*d for z in X[1:7]],*[D*d+n*z for z in X[1:7]]]
        fs=[]
        candidates=[a*n*n+b*n*d+c*d*d for a,b,c in eqs]
        candidates.extend(n*q-m*d for _,_,m,q,_ in opts if (m,q)!=(n,d))
        if len([g for g in candidates if g])<2:
            flex=additional_dkms_condition(k,X,D)
            if flex is not None:candidates.append(flex)
        for g in candidates:
            if not g:continue
            side=[f for f,e in g.factor()[1] if all(z%f for z in guard)]
            if fs and any(f in fs[0] for f in side):continue
            fs.append(side)
            if len(fs)==2:return choice,n,d,fs
    try:return quadratic_spare(abc,X,D)
    except ArithmeticError:
        flex=additional_dkms_condition(k,X,D)
        if flex is None:raise
        return quadratic_spare(abc,X,D,flex)
def main():
    at=int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1]!='generic' else None;rr,X,D=make_chart(at);places=json.loads(Path('four_boundary_places.json').read_text());out={};start=int(sys.argv[2]) if len(sys.argv)>2 else 0;end=int(sys.argv[3]) if len(sys.argv)>3 else 352
    import os
    selected=set(map(int,os.environ.get('FOUR_ROWS','').split()))
    for i,k in enumerate(target()):
        if not start<=i<end or k[0]!=0 or (selected and i not in selected) or (not selected and key_string(k) not in places and at is None):continue
        if not choices(k):continue
        v=make(k,X,D)
        if not v:continue
        ch,n,d,fs=v;deg=[[f.degrees() for f in t] for t in fs];rs=[]
        for a in fs[0]:
            for b in fs[1]:
                rem=a.resultant(b,'h')
                assert rem, (k, a.degrees(), b.degrees())
                for g,e in rem.factor()[1]:
                    if at is not None and g.degrees()[1]<=1:continue
                    rs.append([list(g.degrees()),str(g)])
        out[key_string(k)]=dict(choice=ch,Fs=deg,factors=rs);print(i,k,deg,[i[0] for i in rs],flush=True)
        Path('four_plane_'+str(at)+'_'+str(start)+'.json').write_text(json.dumps(out,default=int))
if __name__=='__main__':main()
