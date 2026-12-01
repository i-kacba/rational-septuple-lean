"""Reconstruct the eleven rows from four bounded entries, with arbitrary heights on the rest."""
import json
import subprocess
import sys
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt, prod
from pathlib import Path
from flint import fmpq as Q


def square_root(q):
    if q<0:return None
    a,b=int(q.p),int(q.q)
    m,n=isqrt(a),isqrt(b)
    return Q(m,n) if m*m==a and n*n==b else None


@lru_cache(maxsize=131072)
def next_entries(parent):
    s=sum(parent)
    e2=sum(a*b for a,b in combinations(parent,2))
    e3=sum(a*b*c for a,b,c in combinations(parent,3))
    m=prod(parent) if len(parent)==4 else 0
    A=(1-m)**2
    B=-2*((1+m)*s+2*e3)
    C=s*s-4*(1+e2+m)
    if not A:
        assert B or C,('unguarded free fibre',parent)
        return (-C/B,) if B else ()
    d=square_root(B*B-4*A*C)
    if d is None:return ()
    return tuple(set(((-B+d)/(2*A),(-B-d)/(2*A))))


def regular(v):
    s=sum(v)-(prod(v) if len(v)==5 else 0)
    return s*s==4*(1+sum(a*b for a,b in combinations(v,2))+sum(prod(q) for q in combinations(v,4)))


@lru_cache(maxsize=131072)
def bond(a,b):
    q=1+a*b
    return q!=0 and square_root(q) is not None


def program(blocks):
    known={0,1,2,4}
    out=[]
    while len(known)<7:
        step=next(b for b in blocks if len(set(b)-known)==1)
        j,=set(step)-known
        out.append((j,[a for a in step if a!=j],sorted(known)))
        known.add(j)
    return out


def main(height):
    rows={k:[b for _,b in v] for k,v in json.loads(Path('five_surface_rows.json').read_text()).items()}
    routes={k:program(bs) for k,bs in rows.items()}
    counts={k:[0,0] for k in rows}
    ncliques=0
    core=set()
    with subprocess.Popen(['./five_surface_cliques',str(height)],text=True,stdout=subprocess.PIPE) as solver:
        for line in solver.stdout:
            seed=tuple(map(Q,line.split())); ncliques+=1
            for a,b,c,e in permutations(seed):
                if a<0:continue
                for d in next_entries(tuple(sorted((a,b,c)))):
                    if d and d not in seed and all(bond(d,z) for z in seed):
                        core.add((a,b,c,d,e))
        assert solver.wait()==0
    print('height',height,'four-cliques',ncliques,'five-entry starts',len(core),flush=True)
    for k,steps in routes.items():
        assert steps[0][0]==3
        def finish(vals,n):
            if n==3:
                counts[k][0]+=1
                if all(regular([vals[i] for i in b]) for b in rows[k]):
                    from fractions import Fraction
                    xs=list(map(lambda q:Fraction(str(q)),vals))
                    assert len(set(xs))==7 and all(xs)
                    for a,b in combinations(xs,2):
                        q=1+a*b
                        assert q>0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
                    print('SEPTUPLE',xs,flush=True)
                    subprocess.run([sys.executable,'../lean/make_submission.py',*map(str,xs),'--out','FiveSurfaceSubmission.lean'],check=True)
                    counts[k][1]+=1
                return
            j,par,known=steps[n]
            for x in next_entries(tuple(sorted(vals[i] for i in par))):
                if x and all(x!=vals[i] and bond(x,vals[i]) for i in known):
                    vals[j]=x
                    finish(vals,n+1)
        for a,b,c,d,e in core:finish([a,b,c,d,e,None,None],1)
        print(k,counts[k],flush=True)
    Path('five_surface_search.json').write_text(json.dumps(dict(height=height,cliques=ncliques,cores=len(core),rows=counts),indent=2)+'\n')


if __name__=='__main__':main(int(sys.argv[1]))
