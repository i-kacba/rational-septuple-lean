"""Lift weak affine residues of four-mark curves to ordinary local square points."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
import sys
import numpy as np
from exceptional_four_real import equations,read
from six_block_modular import rank_mod
from superpositions_weak import regular,pieces,grad_regular,grad_piezas

def residual(eq,x):
    kind,b=eq
    return regular([x[i] for i in b]) if kind=='R' else pieces(x,b)

def pool(p):
    # A nonsquare unit cannot be changed by lifting the residue.
    sq={x*x%p for x in range(p)}
    def extend(x,allowed):
        if len(x)==7:
            yield x
        else:
            for a in allowed:
                yield from extend(x+(a,),tuple(b for b in allowed if (1+a*b)%p in sq))
    return np.array(list(extend((),tuple(range(p)))),dtype=np.int64).T

def inverse_at(eqs,x,p):
    J=[grad_regular(x,b) if k=='R' else grad_piezas(x,b) for k,b in eqs]
    A=[[a%p for a in row]+[int(i==j) for j in range(6)] for i,row in enumerate(J)]
    piv=[]
    for j in range(7):
        i=len(piv);k=next((k for k in range(i,6) if A[k][j]),None)
        if k is None:continue
        A[i],A[k]=A[k],A[i]
        h=pow(A[i][j],-1,p);A[i]=[h*v%p for v in A[i]]
        for k in range(6):
            if k!=i:
                h=A[k][j];A[k]=[(a-h*b)%p for a,b in zip(A[k],A[i])]
        piv.append(j)
        if len(piv)==6:return piv,[row[7:] for row in A]

def ordinary(x,p,m,eqs):
    if any(a%m==0 for a in x) or any((a-b)%m==0 for a,b in combinations(x,2)):return False
    if any((prod(x[i] for pair in b for i in pair)-1)%m==0 for k,b in eqs if k=='P'):return False
    for a,b in combinations(x,2):
        q=(1+a*b)%m
        if not q:return False
        e=0
        while q%p==0:q//=p;e+=1
        if e%2 or pow(q%p,(p-1)//2,p)!=1:return False
    return True

def lift(eqs,x,p):
    ij=inverse_at(eqs,x,p)
    if ij is None:return
    piv,I=ij;free=next(i for i in range(7) if i not in piv)
    for step in (1,2):
        y=x.copy();y[free]+=p*step
        m=p
        for _ in range(8):
            F=[residual(eq,y) for eq in eqs]
            assert all(f%m==0 for f in F)
            for i,j in enumerate(piv):
                y[j]=y[j]%m+m*(-sum(a*(f//m) for a,f in zip(I[i],F))%p)
            m*=p
            if ordinary(y,p,m,eqs):
                assert all(residual(eq,y)%m==0 for eq in eqs)
                return [m,y]

def replay():
    for prime,found in read('exceptional_four_small.json').items():
        p=int(prime)
        for key,(m,x) in found.items():
            assert m in {p**i for i in range(2,10)}
            eqs=equations(tuple(map(int,key.split(','))))
            J=[grad_regular(x,b) if k=='R' else grad_piezas(x,b) for k,b in eqs]
            assert rank_mod(p,J)==6 and all(residual(eq,x)%m==0 for eq in eqs)
            assert ordinary(x,p,m,eqs)
        print(p,len(found),'ordinary boxes verified')

def main(primes):
    rows=[r for n in ('exceptional_four_local.json','exceptional_multi_local.json') for r in read(n)]
    output=Path('exceptional_four_small.json');store=read(output) if output.is_file() else {}
    for p in primes:
        x=pool(p);hit={};masks={};rng=np.random.default_rng(74471+p)
        for r in rows:
            eqs=equations(tuple(r['key']))
            for eq in eqs:
                if eq not in masks:masks[eq]=(residual(eq,x)%p==0)
            cand=np.flatnonzero(np.logical_and.reduce([masks[eq] for eq in eqs]))
            rng.shuffle(cand)
            for i in cand[:96]:
                h=lift(eqs,x[:,i].tolist(),p)
                if h:
                    hit[','.join(map(str,r['key']))]=h
                    break
        store[str(p)]=hit;output.write_text(json.dumps(store))
        print(p,'weak residues',x.shape[1],'ordinary lifts',len(hit),flush=True)

if __name__=='__main__':
    if sys.argv[1:]==['--replay']:replay()
    else:main(map(int,sys.argv[1:]))
