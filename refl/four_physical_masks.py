"""Necessary prime masks for the complete (r,k,h) projection and the physical square scale."""
import json
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import numpy as np
from sympy import primerange
from four_height import EXCLUDED, R, fmpq_mpoly, load_rows, tag
from four_piezas_plane import make_chart, make, tuples
from exceptional_four_real import regular

@lru_cache(maxsize=256)
def powers(p,degree):
    vals=np.arange(p+1,dtype=np.int64)
    rows=[np.ones(p+1,dtype=np.int64)]
    for i in range(degree):
        rows.append(rows[-1]*vals%p)
    a=np.array(rows)
    a[:,-1]=0
    a[-1,-1]=1
    return a

def physical(r,k,h,p,sq,blocks):
    if p in (r,k,h) or r in (0,1,p-1) or (2*r-1)%p==0 or k==0:
        return True
    P=(r*r-1)%p
    Q=(2*r-1)*pow((r-1)**2,-1,p)%p
    M=P*Q%p
    T=(k+Q)*(1+P*k)%p
    J=(h*h-T)%p
    if J==0 or M==1:
        return True
    v=(T*M-h*h)*pow(J,-1,p)%p
    A=v*pow(k,-1,p)%p
    if A==0:
        return True
    if A not in sq:
        return False
    a=sq[A]
    S=2*((1+M+2*Q)*(A+P)+(1+M+2*P)*(v+Q*pow(k,-1,p)))*pow((1-M)**2,-1,p)%p
    diff=2*h*(1+v)*pow(k*(M-1),-1,p)%p
    vals=[0,(S+diff)*pow(2*a,-1,p)%p,(S-diff)*pow(2*a,-1,p)%p,
          a,P*pow(a,-1,p)%p,k*a%p,Q*pow(k*a,-1,p)%p,0]
    if any((1+b*c)%p not in sq for b,c in combinations(vals[1:7],2)):
        return False
    # A nonintegral spare can reduce to infinity only if every active
    # binary quadratic has zero leading coefficient at this integral board.
    # A regular four-block containing the spare is monic.
    active=[q for q in blocks if 0 in q]
    if active and all(7 not in q and (1-prod(vals[i] for i in q if i!=0))%p==0 for q in active):
        return True
    possible=None
    for block in blocks:
        inds=[i for i in block if i!=7]
        def at(z):
            vals[0]=z
            return regular([vals[i] for i in inds])%p
        if 0 not in inds:
            if at(0):
                return False
            continue
        if possible is not None:
            possible=[z for z in possible if at(z)==0]
        else:
            c,v1,v2=at(0),at(1),at(-1)
            b=(v1-v2)*((p+1)//2)%p
            a0=(v1-b-c)%p
            if a0:
                D=(b*b-4*a0*c)%p
                possible=[] if D not in sq else [(-b+sign*sq[D])*pow(2*a0,-1,p)%p for sign in (-1,1)]
            elif b:
                possible=[-c*pow(b,-1,p)%p]
            elif c:
                return False
        if possible==[]:
            return False
    return possible is None or any(all((1+z*x)%p in sq for x in vals[1:7]) for z in possible)

def plane_pairs(f,p):
    dk,dr=map(int,f.degrees())
    coeff=np.zeros((dk+1,dr+1),dtype=np.int64)
    for (i,j),v in f.to_dict().items():
        coeff[i,j]=int(v)%p
    kk,rr=np.nonzero(((powers(p,dk).T@coeff%p)@powers(p,dr))%p==0)
    # Homogeneous necessary square tests include both infinity charts.
    b=(kk!=p).astype(int); a=np.where(b,kk,1)
    n=(rr!=p).astype(int); m=np.where(n,rr,1)
    sq=np.zeros(p,dtype=bool);sq[np.arange(p)**2%p]=True
    good=sq[(b*(n*n*b+(m*m-n*n)*a))%p]&sq[(a*((m-n)**2*a+b*n*(2*m-n)))%p]
    return kk[good],rr[good]

def h_roots(polys,kk,rr,p):
    ok=None
    for f in polys:
        dh,dk,dr=map(int,f.degrees())
        co=np.zeros((dh+1,dk+1,dr+1),dtype=np.int64)
        for (i,j,l),v in f.to_dict().items():
            co[i,j,l]=int(v)%p
        ktab=powers(p,dk)[:,kk]
        rtab=powers(p,dr)[:,rr]
        hc=((co.reshape(-1,dr+1)@rtab%p).reshape(dh+1,dk+1,-1)*ktab).sum(axis=1)%p
        hit=(hc.T@powers(p,dh))%p==0
        ok=hit if ok is None else ok|hit
    return ok

def run(last):
    _,X,D=make_chart()
    dest=Path("four_physical");dest.mkdir(exist_ok=True)
    branches=load_rows()
    owners=defaultdict(list)
    for row,info in branches.items():
        for f in {s for d,s in info["factors"] if s not in EXCLUDED}:
            owners[f].append(row)
    systems={}
    for s,rows in sorted(owners.items(),key=lambda z:len(z[0])):
        key=tag(s);out=dest/(key+".mask")
        if out.exists():
            continue
        for row in rows:
            if row not in systems:
                ix=tuple(map(int,row.split(",")))
                _,_,_,factors=make(ix,X,D)
                blocks=tuples(ix)[1]
                # This R4 is monic in the spare. Finite values of the other
                # six entries force the spare to be integral over Z_p.
                assert any(0 in block and 7 in block for block in blocks)
                systems[row]=factors,blocks
        f=fmpq_mpoly(s,R)
        lines=[]
        for p in primerange(3,last+1):
            kk,rr=plane_pairs(f,p)
            sq={j*j%p:j for j in range(p)}
            allowed=set()
            for row in rows:
                polys,blocks=systems[row]
                ok=h_roots(polys[0],kk,rr,p)&h_roots(polys[1],kk,rr,p)
                for ind,h in zip(*np.nonzero(ok)):
                    r=int(rr[ind])
                    if r not in allowed and physical(r,int(kk[ind]),int(h),p,sq,blocks):
                        allowed.add(r)
            lines.append(str(p)+" "+"".join("1" if j in allowed else "0" for j in range(p+1)))
        out.write_text("\n".join(lines)+"\n")
        print(key,[(int(l.split()[0]),l.count("1")-l.split()[0].count("1")) for l in lines[:8]],flush=True)

if __name__=="__main__":
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 127)
