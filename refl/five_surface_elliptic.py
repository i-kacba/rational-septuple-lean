"""Specialize the product pencil, then lift three elliptic abscissae to four physical entries."""
import json
import sys
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
from cypari2 import Pari
from flint import fmpq as Q
from five_surface_search import bond, next_entries, program, regular, square_root


def points(p,M,height):
    a=p(str(M)); E=p.ellinit([0,1+a,0,a,0]); rank=p.ellrank(E)
    lo,hi=int(rank[0]),int(rank[1]); tors=p.elltors(E)
    infinity=p('[0]');base=[infinity]
    for P,n in zip(tors[2],tors[1]):
        base=[p.elladd(E,R,p.ellmul(E,P,j)) for R in base for j in range(int(n))]
    assert len(base)==int(tors[0])
    span=base; found=list(rank[3])
    radius=8 if len(found)==1 else 3 if len(found)==2 else 1
    for P in found:
        assert p.ellisoncurve(E,P) and p.ellorder(E,P)==0
        span=[p.elladd(E,R,p.ellmul(E,P,j)) for R in span for j in range(-radius,radius+1)]
    xs=set()
    for P in span:
        if len(P)==1:continue
        u=Q(str(P[0]))
        if not u or u in (-1,-M):continue
        if hi and max(abs(int(u.p)),int(u.q))>height:continue
        if square_root(1+u) is not None and square_root(1+M/u) is not None:xs.add(u)
    return xs,dict(rank=[lo,hi],torsion=int(tors[0]),generators=len(found),
                   radius=radius if found else 0,abscissae=len(xs))


def main(H):
    p=Pari();p.default('nbthreads',1);p.allocatemem(64000000,400000000,silent=True)
    rows={k:[b for _,b in v] for k,v in json.loads(Path('five_surface_rows.json').read_text()).items()}
    routes={k:program(bs) for k,bs in rows.items()}
    for M in sorted({Q(a,b) for b in range(1,H+1) for a in range(-H,H+1)
                     if a and a!=b and gcd(a,b)==1}):
        us,rec=points(p,M,10**8)
        used=set();counts={k:0 for k in rows}
        for trip in combinations(sorted(us),3):
            root=square_root(trip[0]*trip[1]*trip[2]/M)
            if not root:continue
            for u,v,w in permutations(trip):
                a,b,c,e=root,u/root,v/root,w/root
                if len({a,b,c,e})!=4 or not all(bond(x,y) for x,y in combinations((a,b,c,e),2)):continue
                used.add((a,b,c,e))
        cache={}
        for seed in used:
            a,b,c,e=seed
            ds=next_entries(tuple(sorted((a,b,c))))
            cache[seed]=[d for d in ds if d and d not in seed and all(bond(d,x) for x in seed)]
        for k,steps in routes.items():
            def lift(v,n):
                if n==3:
                    if all(regular([v[i] for i in bb]) for bb in rows[k]):
                        from fractions import Fraction
                        from math import isqrt
                        import subprocess
                        xs=list(map(lambda q:Fraction(str(q)),v))
                        assert len(set(xs))==7 and all(xs)
                        for x,y in combinations(xs,2):
                            t=1+x*y
                            assert t>0 and isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator
                        print('SEPTUPLE',xs,flush=True)
                        subprocess.run([sys.executable,'../lean/make_submission.py',*map(str,xs),'--out','FiveSurfaceSubmission.lean'],check=True)
                        counts[k]+=1
                    return
                j,par,known=steps[n]
                for x in next_entries(tuple(sorted(v[i] for i in par))):
                    if x and all(x!=v[i] and bond(x,v[i]) for i in known):
                        v[j]=x;lift(v,n+1)
            for (a,b,c,e),ds in cache.items():
                for d in ds:lift([a,b,c,d,e,None,None],1)
        print(json.dumps(dict(M=str(M),**rec,quadruples=len(used),first_completions=sum(map(len,cache.values())),septuples=counts)),flush=True)


if __name__=='__main__':main(int(sys.argv[1]))
