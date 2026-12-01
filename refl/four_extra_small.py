"""Boundary chart with common simple poles, simple zeros and forced double zeros."""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
from math import comb, prod
import json
from pathlib import Path
import sympy as sp

from four_boundary import boundary_candidates, rank
from four_dyadic_model import equations, key_string, target, terms

def chart(k,B):
    big=set(B);tiny=[]
    for typ,blk in equations(k):
        ids=set(sum(blk,()) if typ=="P" else blk);n=len(ids&big)
        if typ=="P" and n==3 or typ=="R" and len(blk)==5 and n==4:
            tiny.append(next(iter(ids-big)))
    if not tiny or len(tiny)!=len(set(tiny)):return
    small=set(range(7))-big-set(tiny)
    rel=[];edges=[]
    for typ,blk in equations(k):
        if typ=="P":
            n=sum(len(big&set(pair)) for pair in blk)
            if n==3:continue
            if n not in (1,2) or any(set(pair)<=big for pair in blk):return
            b=sorted(next(iter(set(pair)-big)) for pair in blk if set(pair)&big)
            low=tuple(i for i in b if i in small)
        else:
            top=sorted(set(blk)&big);low=tuple(sorted(set(blk)&small))
            if len(top)==4 and len(blk)==5:continue
            if len(top)==2:
                edges.append((*top,low));continue
            if len(top)!=3:return
        if not low:return
        rel.append(low)
    if len(set(rel))!=len(rel):return
    seen={B[0]};tree=[];rest=edges.copy()
    while True:
        j=next((j for j,(a,b,_) in enumerate(rest) if (a in seen)!=(b in seen)),None)
        if j is None:break
        a,b,lo=rest.pop(j)
        if b in seen:a,b=b,a
        tree.append((a,b,lo));seen.add(b)
    if seen!=big:return
    return tuple(sorted(tiny)),(tuple(sorted(rel)),tuple(tree),tuple(rest))

@lru_cache(maxsize=1536)
def normalized(eq,big,tiny):
    B=set(big);T=set(tiny)
    coeff={}
    for ex,c in terms(eq):
        start=sum(e*(-1 if i in B else 2 if i in T else 1) for i,e in enumerate(ex))
        options=[range(e+1) if i in B else (e,) for i,e in enumerate(ex)]
        for js in product(*options):
            n=start+sum(js[i] for i in B)
            a=c*prod(comb(ex[i],js[i]) for i in B)
            coeff[n,js]=coeff.get((n,js),0)+a
    lo=min(n for (n,m),c in coeff.items() if c)
    return [(n-lo,m,c) for (n,m),c in coeff.items() if c]

def jet(k,B,T,v,p=1009,degree=6):
    """Use a simple residue branch to distinguish the formal coordinates and guards."""
    eqs=equations(k);cols=[i for i in range(7) if i!=B[0]]
    F=[normalized(e,B,T) for e in eqs]
    initial=[[(m,c) for n,m,c in f if not n] for f in F]
    if any(sum(c*prod(x**n for x,n in zip(v,m)) for m,c in f) for f in initial):
        return
    J=[[sum(c*m[i]*prod(z**(n-(i==l)) for l,(z,n) in enumerate(zip(v,m))) for m,c in f if m[i])
        for i in cols] for f in initial]
    def mod(a):
        return int(a.numerator)*pow(int(a.denominator),-1,p)%p
    A=sp.Matrix([[mod(a) for a in row] for row in J])
    if not int(A.det())%p:return
    I=A.inv_mod(p);m=p**degree
    coords=[int(z.numerator)*pow(int(z.denominator),-1,m)%m for z in v]
    points=lambda i: (1+p*coords[i]) if i in B else p**(3 if i in T else 2)*coords[i]
    def residual(f,modulus):
        powers=[[1,z%modulus,z*z%modulus] for z in coords]
        return sum((p**n)*c*prod(row[e] for row,e in zip(powers,ex)) for n,ex,c in f if n<degree)%modulus
    for d in range(1,degree):
        m0=p**d;f=[residual(z,p*m0) for z in F]
        assert all(y%m0==0 for y in f)
        step=I*sp.Matrix([-y//m0 for y in f])
        for i,y in zip(cols,step):coords[i]+=int(y)%p*m0
    assert not any(residual(z,m) for z in F)
    original=[points(i) for i in range(7)]
    if not all(z%m for z in original) or len({z%m for z in original})!=7:return
    for typ,blk in eqs:
        if typ=="P" and (prod(original[i] for i in sum(blk,()))-p**4)%m==0:return
    return coords

def main():
    from four_boundary import assignments
    dst=Path("four_extra_places.json")
    out={}
    existing=json.loads(Path("four_boundary_places.json").read_text())
    empty=json.loads(Path("four_empty.json").read_text())
    values=tuple(map(Fraction,["1/3","1/2","2/3","1","4/3","3/2","5/3","2","5/2","3","4","5","6"]))
    for k in target():
        key=key_string(k)
        if key in existing or key in empty:continue
        for size in (4,3,5,2,6):
            if key in out:break
            for B in combinations(range(7),size):
                data=chart(k,B)
                if data is None:continue
                T,(rels,tree,rest)=data;small=tuple(sorted(set(range(7))-set(B)-set(T)))
                for a in assignments(small,rels,values):
                    U=dict(zip(small,a));steps=[Fraction(2)/prod(U[i] for i in s) for _,_,s in (*tree,*rest)]
                    for signs in product((-1,1),repeat=len(tree)-1):
                        w={B[0]:Fraction(0)}
                        for (i,j,_),d,sign in zip(tree,steps,(1,*signs)):w[j]=w[i]+sign*d
                        if any(abs(w[i]-w[j])!=d for (i,j,_),d in zip(rest,steps[len(tree):])):continue
                        for td in product((-2,2),repeat=len(T)):
                            v=dict(w);v.update({i:1/z**2-1 for i,z in U.items()});v.update(zip(T,map(Fraction,td)))
                            z=[v[i] for i in range(7)]
                            cert=jet(k,B,T,z)
                            if cert:
                                out[key]=dict(big=B,tiny=T,v=list(map(str,z)),precision=6,test_prime=1009,jet=cert)
                                print(key,B,T,flush=True);break
                        if key in out:break
                    if key in out:break
                if key in out:break
        if out:dst.write_text(json.dumps(out,indent=1))
    print("rational branches",len(out),flush=True)

if __name__=="__main__":
    main()
