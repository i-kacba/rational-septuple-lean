"""Projective sieve on the three tested curves through AS039."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import json
import subprocess
import sys

from flint import fmpq, fmpq_poly
from sympy import primerange

from as039_s3 import H0, P, R0, Y, at_infinity, octad, poly, quad_coeffs, source, square_root, x


def pol(v):
    return fmpq_poly([fmpq(s) for s in v])


def mask(p,F,AB,inf):
    def convert(f):
        return [int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()]

    def evaluate(f,a):
        t=0
        for c in reversed(f):
            t=(t*a+c)%p
        return t

    def converted(F,AB):
        return convert(F),[[convert(c) for c in vals] for vals in AB]

    roots={}
    for r in range(p):
        roots.setdefault(r*r%p,[]).append(r)

    def allowed(f,gs,r):
        data=[[evaluate(poly,r) for poly in row] for row in gs]
        return any(all((a+b*y)*c%p in roots for a,b,c in data)
                   for y in roots.get(evaluate(f,r),()))

    T,C=converted(F,AB)
    U,D=converted(*inf)
    return ''.join('1' if allowed(T,C,a) else '0' for a in range(p))+('1' if allowed(U,D,0) else '0')


def parameters(case, proj):
    if case=='eta':
        return P(str(proj)),P(H0)
    if case=='r':
        return P(R0),P(str(proj))
    return P(str(proj)),P(H0)+P(str(proj))-P(R0)


def decode(case,phys):
    return decode_point(*parameters(case,phys),phys)


def decode_point(r,eta,phys,linear=False):
    if not r or eta in (0,-1,1,-3,3):
        return []
    if not 4*(eta**2-1)*(eta**2-9)*r*r+(eta**2+3)**2:
        return []
    data,F,K=source(r,eta)
    w=square_root(str(F))
    if w is None:
        return []
    found=[]
    for z in {w,-w}:
        t=P(str(z))/K
        a,b,c,e,s,*_=data
        D=a+b+c+2*a*b*c
        dp,dm=D+2*r*s*t,D-2*r*s*t
        board=(a,b,dp,e)
        if prod(board)==1:
            if not linear:
                continue
            S=sum(board)
            L=-4*(S+sum(prod(q) for q in combinations(board,3)))
            C=S*S-4*(2+sum(prod(q) for q in combinations(board,2)))
            if not L:
                assert C or not all(1+u*v for u,v in combinations(board,2))
                continue
            xs=tuple(Fraction(str(q)) for q in (a,b,c,dp,dm,e,-C/L))
        else:
            xs=tuple(Fraction(str(a)) for a in octad(r,data,t,both=False))
        A=1+xs[4]*xs[6]
        B=1+xs[2]*xs[6]
        if square_root(A) is None or square_root(B) is None:
            continue
        sq=[square_root(1+a*b) for a,b in combinations(xs,2)]
        assert all(s is not None for s in sq),(case,phys,xs)
        reasons=[]
        if not all(xs):
            reasons.append('zero entry')
        if len(set(xs))!=7:
            reasons.append('collision')
        rec=dict(parameter=str(phys),entries=list(map(str,xs)),reasons=reasons)
        found.append(rec)
        if not reasons:
            print('SEPTUPLE',rec,flush=True)
            subprocess.run([sys.executable,'../lean/make_submission.py',*rec['entries'],
                            '--out','AS039Submission.lean'],check=True)
    return found


def omitted_poles(case):
    r,eta=parameters(case,x)
    data,F,K=source(r,eta)
    a,b,c,e,s,*_=data
    P0=poly(F)
    ds=2*r*s*P.Mod(Y,Y*Y-F)/K
    D=a+b+c+2*a*b*c
    candidates={Fraction(i,2) for i in (-2,-1,1,2)} if case!='r' else set()
    for sign in (-1,1):
        u,v,_=quad_coeffs(a*b*e*(D+sign*ds)-1)
        N=u*u-v*v*P0
        assert N
        candidates.update(Fraction(str(-g[0]/g[1])) for g,_ in N.factor()[1] if g.degree()==1)
    returns=[rec for z in sorted(candidates) for rec in decode_point(*parameters(case,z),z,linear=True)]
    return dict(case=case,parameters=list(map(str,sorted(candidates))),returns=returns)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('case',choices=('eta','r','line'))
    ap.add_argument('--height',type=int,default=10**6)
    ap.add_argument('--last-prime',type=int,default=251)
    ap.add_argument('--poles',action='store_true')
    args=ap.parse_args()
    if args.poles:
        rec=omitted_poles(args.case)
        Path(f'as039_{args.case}_poles.json').write_text(json.dumps(rec,indent=1)+'\n')
        print(args.case,len(rec['parameters']),rec['returns'],flush=True)
        return
    target=Path(f'as039_{args.case}.json')
    data=json.loads(target.read_text())
    F=pol(data['base'])
    AB=[tuple(map(pol,rr)) for rr in data['functions']]
    inf=at_infinity(F,AB)
    path=Path(f'as039_{args.case}.mask')
    masks={}
    for p in primerange(3,args.last_prime+1):
        try:
            masks[p]=mask(p,F,AB,inf)
        except ValueError:
            continue
    path.write_text(''.join(f'{p} {s}\n' for p,s in masks.items()))
    counters={str(p):s.count('1') for p,s in masks.items()}
    print(args.case,'projective masks',counters,flush=True)
    result=dict(case=args.case,height=args.height,primes=counters,projective_survivors=0,returns=[])
    if bad:=[p for p,s in masks.items() if '1' not in s]:
        result['obstructions']=bad
    else:
        args_sieve=['./as039_projection_sieve',str(args.height),str(args.height),str(path),'all']
        with subprocess.Popen(args_sieve,text=True,stdout=subprocess.PIPE) as run:
            for line in run.stdout:
                a,b=map(int,line.split())
                result['projective_survivors']+=1
                result['returns']+=decode(args.case,Fraction(a,b))
            if run.wait():
                raise RuntimeError(f'sieve exited {run.returncode}')
    Path(f'as039_{args.case}_sieve.json').write_text(json.dumps(result,indent=1)+'\n')
    print(args.case,result['projective_survivors'],len(result['returns']),flush=True)


if __name__=='__main__':
    main()
