"""Boundary chart with large entries 1/t+y_i and small entries t*c_j."""
from four_dyadic_model import *
from itertools import product
from functools import lru_cache
from collections import Counter
import sys
def readout(f):return json.loads(Path(f).read_text())
def chart(key,big):
    B=set(big);rels=[];edges=[]
    for typ,blk in equations(key):
        if typ=='P':
            sides=[B.intersection(pair) for pair in blk]
            if any(len(side)>1 for side in sides) or not any(sides):return
            small=tuple(sorted(next(iter(set(pair)-side)) for pair,side in zip(blk,sides) if side))
            rels.append(small)
        else:
            top=tuple(sorted(set(blk)&B)); low=tuple(sorted(set(blk)-B))
            if len(top)==2:edges.append((*top,low))
            elif len(top)==3:rels.append(low)
            else:return
    if len(set(rels))!=len(rels):return
    seen={big[0]};tree=[];rest=[];todo=edges.copy()
    while todo:
        choice=next((k for k,(i,j,s) in enumerate(todo) if (i in seen)!=(j in seen)),None)
        if choice is None:break
        i,j,s=todo.pop(choice)
        if j in seen:i,j=j,i
        tree.append((i,j,s));seen.add(j)
    if seen!=B:return
    return tuple(sorted(rels)),tuple(tree),tuple(todo)
@lru_cache(None)
def assignments(small,rels,values):
    out=[];u={}
    def rec():
        if len(u)==len(small):out.append(tuple(u[j] for j in small));return
        j=max((j for j in small if j not in u),key=lambda j:sum(100 if len(r)==1 or all(k in u or k==j for k in r) else 1 for r in rels if j in r))
        for a in values:
            u[j]=a
            if all(len(r)>1 and (not all(i in u for i in r) or abs(u[r[0]]-u[r[1]])==1 or u[r[0]]+u[r[1]]==1) or len(r)==1 and (r[0] not in u or u[r[0]]==2) for r in rels):rec()
            del u[j]
    rec();return tuple(out)
def boundary_candidates(big,data,values):
    rels,tree,rest=data;B=set(big);small=tuple(sorted(set(range(7))-B));p=1009
    def mod(q):return q.numerator*pow(q.denominator,-1,p)%p
    for a in assignments(small,rels,values):
        u=dict(zip(small,a));A=tuple(Fraction(2)/prod(u[i] for i in s) for _,_,s in (*tree,*rest));M=tuple(map(mod,A))
        for signs in product((1,-1),repeat=len(tree)-1):
            ss=(1,*signs);Y={big[0]:0}
            for ((i,j,_),d,b) in zip(tree,M,ss):Y[j]=(Y[i]+b*d)%p
            if any((Y[i]-Y[j])**2%p!=d*d%p for (i,j,_),d in zip(rest,M[len(tree):])):continue
            y={big[0]:Fraction(0)}
            for ((i,j,_),d,b) in zip(tree,A,ss):y[j]=y[i]+b*d
            if any(abs(y[i]-y[j])!=d for (i,j,_),d in zip(rest,A[len(tree):])):continue
            v=[y[i] if i in B else 1/u[i]**2-1 for i in range(7)]
            yield v
def initial_gradient(eq,big,v):
    B=set(big);k,b=eq;g=[Fraction(0)]*7
    if k=='P':
        low=[next(iter(set(h)-B)) for h in b if B.intersection(h)]
    else:
        t=sorted(set(b)&B);low=sorted(set(b)-B)
        if len(t)==2:
            i,j=t;d=v[i]-v[j];g[i]=2*d;g[j]=-2*d
            for h in low:g[h]=-4*prod(1+v[k] for k in low if k!=h)
            return g
    if len(low)==1:g[low[0]]=-4
    else:
        i,j=low;a,b=v[i],v[j];g[i]=2*(a*b-1)*b-4*(1+b);g[j]=2*(a*b-1)*a-4*(1+a)
    return g
def rank(A,p=1009):
    from six_block_modular import rank_mod
    return rank_mod(p,[[x.numerator*pow(x.denominator,-1,p)%p for x in r] for r in A])
def normeq(eq,big,t,x):
    # Evaluate using the split form to eliminate the two negative powers identically.
    k,b=eq;B=set(big)
    if k=='P':
        qq=[prod(1+t*x[i] if i in B else x[i] for i in pair)*t**(2-2*len(B.intersection(pair))) for pair in b]
        return (prod(qq)-1)**2-4*(1+qq[0])*(1+qq[1])
    up=sorted(set(b)&B);low=sorted(set(b)-B);raw=lambda i:1+t*x[i] if i in B else x[i]
    if len(up)==3:
        v=[raw(i) for i in b]; s=sum(raw(i) for i in up)+t*t*sum(raw(i) for i in low)
        if len(b)==5:s-=prod(v)
        ee=0
        for k in (0,2,4):
            for h in combinations(b,k):ee+=t**(2+k-2*len(B.intersection(h)))*prod(raw(i) for i in h)
        return s*s-4*ee
    i,j=up;a,c,*other=low
    if not other:
        h=x[i]-x[j]+t*(x[a]-x[c]);return h*h-4*(1+raw(i)*x[a])*(1+raw(j)*x[c])
    d=other[0];h=x[i]-x[j]+t*(x[a]+x[c]-x[d]+2*raw(i)*x[a]*x[c]+raw(i)*raw(j)*x[a]*x[c]*x[d]);return h*h-4*(1+raw(i)*x[a])*(1+raw(i)*x[c])*(1+t*t*x[a]*x[c])*(1+raw(j)*x[d])
def check(k,big,v,p=1009):
    eq=equations(k);J=[initial_gradient(e,big,v) for e in eq]
    if rank(J,p)!=6:return
    # Mod-p jets distinguish rational power series, including higher-order separations.
    L=5;m=p**L;xm=[q.numerator*pow(q.denominator,-1,m)%m for q in v];xx=xm.copy();B=set(big);cols=[i for i in range(7) if i!=big[0]]
    # P uses scaled leading variables for large entries (1+t*y), not their offsets.
    a=sp.Matrix([[J[i][j].numerator*pow(J[i][j].denominator,-1,p)%p for j in cols] for i in range(6)]).inv_mod(p)
    for h in range(1,L):
        f=[normeq(e,big,p,xx) for e in eq];assert all(z%p**h==0 for z in f),(k,big,v,h)
        d=a*sp.Matrix([-z//p**h for z in f])
        for j,w in zip(cols,d):xx[j]=(xx[j]+int(w)%p*p**h)%m
    assert all(normeq(e,big,p,xx)%m==0 for e in eq)
    if any(xx[j]==0 for j in cols if j not in B):return
    if any(xx[i]==xx[j] for i,j in combinations(range(7),2) if (i in B)==(j in B)):return
    for e in eq:
        if e[0]=='P':
            b=sum(e[1],());n=len(set(b)&B);z=prod(1+p*xx[i] if i in B else xx[i] for i in b)*p**(4-2*n)
            if (z-1)%m==0:return
    return dict(big=big,v=list(map(str,v)),precision=L,jet=xx)
def main():
    values=tuple(map(Fraction,sys.argv[1:] or ['1/2','1','3/2','2','3','4']));out={};stats=Counter();dst=Path('four_boundary_places.json')
    for n,k in enumerate(target()):
        key=key_string(k)
        for num in (3,4,2,5,6):
            if key in out:break
            for B in combinations(range(7),num):
                data=chart(k,B)
                if data is None:continue
                stats['charts']+=1
                for v in boundary_candidates(B,data,values):
                    stats['candidates']+=1;res=check(k,B,v)
                    if res:out[key]=res;print('place',key,B,res['v'],flush=True);break
                if key in out:break
        if n%10==0:dst.write_text(json.dumps(out))
    dst.write_text(json.dumps(out));print('rational places',len(out),stats,flush=True)
if __name__=='__main__':main()
