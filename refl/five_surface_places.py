"""Find ordinary all-place branches at a rational point over a pole of a physical entry."""
import json
from itertools import combinations, product
from math import prod
from pathlib import Path
from flint import fmpz_mpoly_ctx
from sympy import Matrix


def chart(high,small,blocks):
    fixed=min(high)
    labels=[i for i in range(7) if i!=fixed]
    ctx=fmpz_mpoly_ctx.get(('s',*('a'+str(i) for i in labels)))
    s,*gens=ctx.gens()
    u=dict(zip(labels,gens)); u[fixed]=ctx.constant(0)
    x=[]
    for i in range(7):
        if i in high: x.append((1+2*s*u[i],s))
        elif i in small: x.append((2*s*s*u[i],1))
        else: x.append((s*(u[i]**2-1),1))
    forms=[]
    for b in blocks:
        e=[ctx.constant(1)]
        for i in b:
            n,d=x[i]; e=[d*a+n*c for a,c in zip(e+[0],[0]+e)]
        f=(e[1]-(e[5] if len(b)==5 else 0))**2-4*e[0]*(e[0]+e[2]+e[4])
        while f and not f%s: f//=s
        forms.append(f)
    return labels,x,forms


def centres(high,low,small,blocks):
    edges=[(sorted(set(b)&high),set(b)-high-small) for b in blocks if len(set(b)&high)==2]
    lanes=sorted(low-small); small=sorted(small)
    for zs in product((1,2,3),repeat=len(lanes)):
        base=dict(zip(lanes,zs))
        weights=[prod(base[i] for i in other) for _,other in edges]
        for signs in product((-1,1),repeat=len(edges)):
            u={min(high):0}
            weighted=[(i,j,m*d) for ((i,j),_),m,d in zip(edges,weights,signs)]
            for idx in sorted(high):
                if idx not in u:u[idx]=7*idx
                for _ in high:
                    for i,j,w in weighted:
                        if i in u and j not in u:u[j]=u[i]+w
                        elif j in u and i not in u:u[i]=u[j]-w
            if any(u[j]-u[i]!=w for i,j,w in weighted):continue
            for ws in product((-1,1),repeat=len(small)):
                yield {**base,**u,**dict(zip(small,ws))}


def lift(labels,x,forms,center):
    a=[center[i] for i in labels]
    if any(f(0,*a) for f in forms):return
    j=Matrix([[int(f.derivative(i+1)(0,*a)) for i in range(6)] for f in forms])
    piv=j.rref()[1]
    if len(piv)!=5:return
    free,=set(range(6))-set(piv)
    p=101
    A=j[:,piv]
    if int(A.det())%p==0:return
    inv=A.inv_mod(p)
    for slope in (1,3,-2):
        z=a.copy();z[free]+=p*slope
        mod=p
        for prec in range(2,17):
            errors=[int(f(p,*z)) for f in forms]
            assert all(v%mod==0 for v in errors)
            correction=inv*Matrix([-v//mod for v in errors])
            for i,v in zip(piv,correction):z[i]+=mod*(int(v)%p)
            mod*=p
            if prec<4:continue
            def at(f):return int(f(p,*z) if callable(f) else f)
            values=[(at(n),at(d)) for n,d in x]
            guard=[n for n,d in values]
            for (n,d),(m,e) in combinations(values,2):guard.extend([n*e-m*d,d*e+n*m])
            if all(g%mod for g in guard):
                return dict(center=a,free_label=labels[free],slope=slope,minor=int(A.det()),p=p,precision=prec)


def find(blocks):
    for n in range(2,7):
        for T in combinations(range(7),n):
            high=set(T); low=set(range(7))-high
            counts=[len(set(b)&high) for b in blocks]
            if any(k!=2 and (k!=4 or len(b)!=5) for k,b in zip(counts,blocks)):continue
            lows=[next(iter(set(b)-high)) for b,k in zip(blocks,counts) if k==4]
            if len(set(lows))!=len(lows):continue
            small=set(lows)
            labels,x,forms=chart(high,small,blocks)
            for seed in centres(high,low,small,blocks):
                ans=lift(labels,x,forms,seed)
                if ans:return dict(high=T,small=sorted(small),**ans)


if __name__=='__main__':
    rows=json.loads(Path('five_surface_rows.json').read_text())
    for k,row in rows.items():
        print(json.dumps(dict(row=k,place=find([b for _,b in row]))),flush=True)
