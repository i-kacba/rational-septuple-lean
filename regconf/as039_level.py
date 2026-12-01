"""Geometry and sieve for the constant-A component through AS039."""

import argparse
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import json
import subprocess
import sys

import numpy as np
from flint import fmpq, fmpq_poly, fmpq_mpoly, nmod_mpoly_ctx
from sympy import primerange

from as039_fibres import C, univariate
from as039_s3 import P
from as039_sieve import decode_point


def load_level():
    raw=json.loads(Path('as039_fibres_level.json').read_text())
    F=fmpq_mpoly(raw['level_polynomial'],C)
    n,d=(fmpq_mpoly(f,C) for f in raw['B'])
    g=n.gcd(d)
    return F,n//g,d//g


def primitive(f):
    vals=f.coeffs()
    n=lcm(*(int(v.denominator) for v in vals))
    m=gcd(*(int(v*n) for v in vals))
    return f*fmpq(n,m)


def geometry(exact):
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'refl'))
    from four_genus_bound import R, bound

    F,n,d=load_level()
    F=primitive(F)
    if exact:
        from four_genus import get_genus

        coeff=R.from_dict(F.to_dict())
        print('exact genus started',coeff.degrees(),flush=True)
        result=get_genus(str(coeff))
        print(result['low'],result['high'],flush=True)
        return result
    cases=[]
    for swap in (False,True):
        f=R.from_dict({ex[::-1] if swap else ex:v for ex,v in F.to_dict().items()})
        b=bound(str(f))
        cases.append(b)
    lower=max(r['low'] for r in cases)
    print('level plane lower',lower,flush=True)
    G=(primitive(n*d),F)
    p=65521
    ctx=nmod_mpoly_ctx.get(C.names(),p)
    def mod(f):
        res=ctx.from_dict({ij:int(a.numerator)*pow(int(a.denominator),-1,p)%p for ij,a in f.to_dict().items()})
        assert res.degrees()==f.degrees()
        return res
    Q,S=map(mod,G)
    print('level resultant degrees',Q.degrees(),S.degrees(),flush=True)
    rho=S.resultant(Q,0)
    assert rho
    sc=S.degrees()[0]
    lc=ctx.from_dict({(0,j):a for (i,j),a in S.to_dict().items() if i==sc})
    avoid=S.discriminant(0)*lc
    assert avoid
    odd=sum(g.degrees()[1] for g,e in rho.factor_squarefree()[1] if e==1 and g.gcd(avoid).is_constant())
    result=dict(plane_projections=cases,plane_genus_lower=lower,prime=p,simple_B_branch=int(odd),
                full_genus_lower=2*lower-1+int(odd)//2)
    print(result,flush=True)
    return result


def exact_branch_projection():
    F,n,d=load_level()
    Q=primitive(n*d)
    F=primitive(F)
    print('exact branch resultant started',F.degrees(),Q.degrees(),flush=True)
    Norm=univariate(F.resultant(Q,0),1)
    assert Norm
    print('exact resultant degree',Norm.degree(),flush=True)
    factors=[]
    for f,m in Norm.factor()[1]:
        r=dict(coeffs=list(map(str,f.coeffs())),degree=f.degree(),order=int(m))
        factors.append(r)
        print(r['degree'],r['order'],r['coeffs'] if r['degree']<5 else '',flush=True)
    return factors


def modulo_matrix(f,p):
    di,dj=map(int,f.degrees())
    M=np.zeros((di+1,dj+1),dtype=np.int64)
    for ij,c in f.to_dict().items():
        M[ij]=int(c.numerator)*pow(int(c.denominator),-1,p)%p
    return M


def mask(p,F,sq_test):
    M,N=modulo_matrix(F,p),modulo_matrix(sq_test,p)
    z=np.arange(p,dtype=np.int64)
    def powers(j):
        T=np.ones((j+1,p),dtype=np.int64)
        for i in range(1,j+1):
            T[i]=T[i-1]*z%p
        return T
    def eval_poly(A):
        i,j=(a-1 for a in A.shape)
        return ((powers(i).T@A)%p@powers(j))%p
    squares=np.zeros(p,dtype=bool); squares[z*z%p]=True
    valid=np.any((eval_poly(M)==0)&squares[eval_poly(N)],axis=0)
    # Keep the entire exceptional r=infinity direction whenever the level
    # equation permits it. The square gate can only shrink this mask.
    valid|=(M[-1]@powers(M.shape[1]-1)%p)==0
    infinity=bool(M[-1,-1]==0 or np.any((M[:,-1]@powers(M.shape[0]-1)%p)==0))
    return ''.join('1' if x else '0' for x in (*valid,infinity))


def sieve(height):
    F,n,d=load_level()
    F=primitive(F)
    # Scale the product by a rational square when clearing denominators.
    sq=n*d
    L=lcm(*(int(c.denominator) for c in sq.coeffs()))
    sq*=L*L
    masks={p:mask(p,F,sq) for p in primerange(3,252)}
    file=Path('as039_level.mask')
    file.write_text(''.join(f'{p} {s}\n' for p,s in masks.items()))
    result=dict(height=height,primes={p:s.count('1') for p,s in masks.items()},survivors=[],returns=[])
    print('level mask sizes',result['primes'],flush=True)
    with subprocess.Popen(['./as039_projection_sieve',str(height),str(height),str(file),'all'],
                          stdout=subprocess.PIPE,text=True) as run:
        for line in run.stdout:
            a,b=map(int,line.split())
            v=Fraction(a,b)
            result['survivors'].append(str(v))
            if v in (0,-1,1,-3,3):
                continue
            X=univariate(F.subs({'eta':fmpq(a,b)}),0)
            if not X:
                result.setdefault('vertical',[]).append(str(v))
                continue
            for f,_ in X.factor()[1]:
                if f.degree()!=1:
                    continue
                r=Fraction(str(-f[0]/f[1]))
                u,e=fmpq(*r.as_integer_ratio()),fmpq(a,b)
                t=d(u,e)
                if t and n(u,e)/t<0:
                    continue
                for rec in decode_point(P(str(r)),P(str(v)),v):
                    xs=list(map(Fraction,rec['entries']))
                    if 1+xs[4]*xs[6]==Fraction(127021672801,4061895289):
                        result['returns'].append(rec|dict(r=str(r)))
        if run.wait():
            raise RuntimeError(f'sieve exited {run.returncode}')
    print('level sieve',len(result['survivors']),len(result['returns']),flush=True)
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=('geometry','exact','sieve','branch'))
    ap.add_argument('--height',type=int,default=10**6)
    args=ap.parse_args()
    if args.mode=='sieve':
        ans=sieve(args.height)
    elif args.mode=='branch':
        ans=exact_branch_projection()
    else:
        ans=geometry(args.mode=='exact')
    Path(f'as039_level_{args.mode}.json').write_text(json.dumps(ans,indent=1)+'\n')
