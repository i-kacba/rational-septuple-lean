"""Gauss-map ranks for control surfaces mapped to a fixed elliptic threefold."""
import json
from itertools import combinations
from math import prod
from flint import nmod_mat as Mat,nmod_mpoly_ctx as Context
from atlas_busy import controls,QUARTETS,regular,EDGES

def gradient(f,x,p):
    # Every equation has separate degree at most two in each physical label.
    out=[]
    for j in range(7):
        lo=x[:];hi=x[:];lo[j]-=1;hi[j]+=1;out.append((f(hi)-f(lo))*pow(2,-1,p)%p)
    return out

def cross(a,b,p):
    return [(a[(j+1)%3]*b[(j+2)%3]-a[(j+2)%3]*b[(j+1)%3])%p for j in range(3)]

def gaussian(x,bs,Q,extra,p):
    M=prod(x[j] for j in Q)%p
    if M in (0,1):return
    eq=[lambda v,b=b:regular([v[i] for i in b]) for b in bs]+[lambda v:prod(v[i] for i in Q)-M]
    if extra is not None:eq.append(lambda v:v[extra]-x[extra])
    assert len(eq)==5 and all(f(x)%p==0 for f in eq)
    J=[gradient(f,x,p) for f in eq]; parcols=None
    for i,j in combinations(range(7),2):
        T=Mat(J+[[int(k==v) for k in range(7)] for v in (i,j)],p)
        if T.rank()==7:parcols=(i,j);break
    if parcols is None:return
    inv=T.inv(); directions=[[int(inv[k,which]) for k in range(7)] for which in (5,6)]
    ctx=Context.get(('s','t'),p);s,t=ctx.gens()
    X=[a+b*s+c*t for a,b,c in zip(x,*directions)];F=[f(X).to_dict() for f in eq]
    for h in ((2,0),(1,1),(0,2)):
        w=inv*Mat([[-f.get(h,0)] for f in F]+[[0],[0]],p);X=[v+int(w[k,0])*s**h[0]*t**h[1] for k,v in enumerate(X)]
    mats=[[] for _ in range(6)]
    for j in Q[1:]:
        U=(X[Q[0]]*X[j]).to_dict();v,a,b,aa,ab,bb=[int(U.get(h,0)) for h in ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))]
        S=v*(v+1)*(v+M)%p
        if not S:return
        r=(3*v*v+2*(M+1)*v+M)*pow(2*S,-1,p)%p
        for dest,c in zip(mats,(a,b,2*aa-r*a*a,ab-r*a*b,ab-r*a*b,2*bb-r*b*b)):dest.append(c%p)
    A,B,As,At,Bs,Bt=mats;N=cross(A,B,p)
    Ns=[(a+b)%p for a,b in zip(cross(As,B,p),cross(A,Bs,p))];Nt=[(a+b)%p for a,b in zip(cross(At,B,p),cross(A,Bt,p))]
    det=int(Mat([N,Ns,Nt],p).det())
    if not det:return
    return dict(Q=Q,M=M,extra=extra,parameters=parcols,normal=N,ds=Ns,dt=Nt,det=det)

def main():
    for kind,idx,bs,x in controls():
        for p in (1009,1013,1019,1021,1031,1033,1039,1049):
            if any(z.denominator%p==0 for z in x):continue
            v=[z.numerator*pow(z.denominator,-1,p)%p for z in x]
            if len(set(v))!=7 or 0 in v or any((1+v[i]*v[j])%p==0 for i,j in EDGES):continue
            hits=[]
            for Q in QUARTETS:
                for g in ([None] if kind==47 else [next(i for i in range(7) if i not in Q)]):
                    ans=gaussian(v,bs,Q,g,p)
                    if ans:hits.append(ans)
            if hits:break
        assert hits,(kind,idx)
        print(json.dumps(dict(type=kind,id=idx,x=list(map(str,x)),p=p,certificates=hits)),flush=True)

if __name__=='__main__':main()
