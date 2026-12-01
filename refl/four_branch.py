"""Identify plane components lifted by ordinary transverse characteristic-zero source branches."""
from four_height import *
from four_piezas_plane import target,key_string,tuples,equations,terms
from exceptional_marks import rank_mod
from itertools import combinations
from math import prod
from flint import nmod_mpoly_ctx
import sys
def regular(x,p):
    e=[1,0,0,0,0,0]
    for v in x:
        for i in range(5,0,-1):e[i]=(e[i]+v*e[i-1])%p
    return ((e[1]-e[5])**2-4*(1+e[2]+e[4]))%p
def rank7(xs,key,p):
    J=[]
    for eq in equations(key):
        row=[0]*7
        for mon,c in terms(eq):
            v=int(c)*prod(pow(x,n,p) for x,n in zip(xs,mon))%p
            for i,n in enumerate(mon):row[i]=(row[i]+v*n*pow(xs[i],-1,p))%p
        J.append(row)
    a,b,c,d=xs[3:7];P=a*b;Q=c*d;M=P*Q;U=(2+Q)*(M-1)-(1+2*P+M)*Q;V=P*(M-1)-(1+2*P+M)*P
    return rank_mod(p,[*J,[0,0,0,b*U,a*U,d*V,c*V]])==7
def data(s,p):
    f=fmpq_mpoly(s,R);dk,dr=map(int,f.degrees());M=np.zeros((dr+1,dk+1),dtype=np.int64)
    for (i,j),c in f.to_dict().items():M[j,i]=int(c)%p
    return ((powers(p,dr).T@M)%p@powers(p,dk))%p
def quadratic_witness(key,ext,X,valid,rs,ks,p,sq):
    for z in X[1:7]:valid=valid&(z!=0)
    for a,b in combinations(X[1:7],2):valid=valid&(a!=b)&(sq[(1+a*b)%p]>0)
    for i,j in zip(*np.where(valid)):
        board=[int(z[i,j]) for z in X[1:7]]
        xs=[0,*board]
        if any(regular([xs[t] for t in block if t!=7],p) for block in ext if 0 not in block):continue
        allowed=set(range(1,p))-set(board)
        for t in board:allowed={c for c in allowed if sq[(1+t*c)%p]>0}
        for c in allowed:
            xs[0]=c
            if any(regular([xs[t] for t in block if t!=7],p) for block in ext):continue
            for kind,block in equations(key):
                if kind=="R":
                    if regular([xs[t] for t in block],p):break
                else:
                    a,b=[prod(xs[t] for t in edge)%p for edge in block]
                    if a*b%p==1 or ((a*b-1)**2-4*(1+a)*(1+b))%p:break
            else:
                if rank7(xs,key,p):return dict(p=p,r=int(rs[i]),k=int(ks[i]),h=int(j),x=xs)
def lift(key,ch,p,rs,ks):
    _,ext=tuples(key);sq=np.full(p,-1,dtype=np.int64);iv=np.array([0,*[pow(v,-1,p) for v in range(1,p)]],dtype=np.int64)
    for i in range(p):sq[i*i%p]=i
    def ivv(a):return iv[a%p]
    def product(it):
        val=1
        for v in it:val=val*v%p
        return val
    r,k=rs[:,None],ks[:,None];h=np.arange(p,dtype=np.int64)
    P=(r*r-1)%p;Q=(2*r-1)*ivv((r-1)**2)%p;M=P*Q%p;D0=(k+Q)*(1+P*k)%p;den=(h*h-D0)%p;v=(D0*M-h*h)*ivv(den)%p;A=v*ivv(k)%p;s=sq[A]
    S=2*((1+M+2*Q)*(A+P)+(1+M+2*P)*(v+Q*ivv(k)))*ivv((1-M)**2)%p
    diff=2*h*(1+v)*ivv(k*(M-1))%p
    X=[0,(S+diff)*ivv(2*s)%p,(S-diff)*ivv(2*s)%p,s,P*ivv(s)%p,v*ivv(s)%p,Q*ivv(k*s)%p,0]
    mode,i,j=ch
    if mode=='quadratic':
        valid=(s>0)&(k!=0)&(r!=1)&(M!=1)&(den!=0)&(D0!=0)
        return quadratic_witness(key,ext,X,valid,rs,ks,p,sq)
    if mode=='sibling':
        base=[X[t] for t in ext[i] if t!=0];pr=product(base);den2=(1-pr)**2%p
        N=((1+pr)*sum(base)+2*sum(product(c) for c in combinations(base,3)))%p
        X[0]=(2*N*ivv(den2)-X[j])%p
    else:
        u,w=set(ext[i]),set(ext[j]);a,b=sorted((u&w)-{0,7});l=next(iter(u-w));m=next(iter(w-u));den2=(2+4*X[a]*X[b])%p
        X[0]=(X[l]+X[m]-2*(X[a]+X[b]))*ivv(den2)%p
    ok=(s>0)&(k!=0)&(r!=1)&(M!=1)&(den!=0)&(den2!=0)&(D0!=0)
    for v0 in X[:7]:ok=ok&(v0!=0)
    for a,b in combinations(X[:7],2):ok=ok&(a!=b)&(sq[(1+a*b)%p]>0)
    for typ,blk in equations(key):
        if typ=='R':ok=ok&(regular([X[t] for t in blk],p)==0)
        else:
            aa,bb=[product(X[t] for t in pair) for pair in blk]
            ok=ok&((aa*bb-1)%p!=0)&(((aa*bb-1)**2-4*(1+aa)*(1+bb))%p==0)
    for i,j in zip(*np.where(ok)):
        xs=[int(x[i,j]) for x in X[:7]]
        if rank7(xs,key,p):return dict(p=p,r=int(rs[i]),k=int(ks[i]),h=int(h[j]),x=xs)
def absolute(s):
    f=fmpq_mpoly(s,R);dk,dr=map(int,f.degrees());total=int(f.total_degree())
    for p in (7,11,13,17,19,23,29,31,37,41,43):
        ctx=nmod_mpoly_ctx.get(('k','r'),p)
        ff=ctx.from_dict({ij:int(c)%p for ij,c in f.to_dict().items()})
        if int(ff.total_degree())!=total or len(ff.factor()[1])!=1 or ff.factor()[1][0][1]!=1:continue
        for r,k in zip(*np.where(data(s,p)==0)):
            if ff.derivative('k')(int(k),int(r)) or ff.derivative('r')(int(k),int(r)):return [p,int(k),int(r)]
def main():
    rows=load_rows();base=Path('four_branch.json');out=json.loads(base.read_text()) if base.exists() else {}
    for ky,info in rows.items():
        key=tuple(map(int,ky.split(',')));forms=list(dict.fromkeys(s for d,s in info['factors']));found=out.setdefault(ky,{})
        for p in (37,61,83,101,127,151,179,211,251):
            left=[s for s in forms if s not in EXCLUDED and tag(s) not in found]
            if not left:break
            masks={s:(data(s,p)==0) for s in forms};count=sum(m.astype(int) for m in masks.values())
            for s in left:
                r,k=np.where(masks[s]&(count==1))
                if len(r):
                    val=lift(key,info['choice'],p,r,k)
                    if val:found[tag(s)]=val
        base.write_text(json.dumps(out));print(ky,len(found),len([s for s in forms if s not in EXCLUDED]),flush=True)
    absfile=Path('four_absolute.json');absdata={}
    for s in {s for info in rows.values() for _,s in info['factors'] if s not in EXCLUDED}:
        fn=Path('four_genera',tag(s)+'.json')
        if not fn.exists() or not json.loads(fn.read_text())['abs_certificate']:absdata[tag(s)]=absolute(s)
    absfile.write_text(json.dumps(absdata))
if __name__=='__main__':main()
