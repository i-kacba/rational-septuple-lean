"""Finite affine residue search and exact p-adic Newton certificates."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import combinations, product
from functools import lru_cache
from math import gcd, prod
import json

import numpy as np

from five_mark_surface_fibres import claimed, vieta_system
from five_mark_surfaces import HERE, blocks, key_string, surfaces
from four_dyadic_model import terms


def valuation(a,p):
    if not a:
        return 10**6
    n = 0
    while a%p==0:
        n += 1
        a //= p
    return n


@lru_cache(maxsize=256)
def primitive(eq):
    data = terms(eq)
    d = gcd(*(a for _,a in data))
    return tuple((m,a//d) for m,a in data)


@lru_cache(maxsize=512)
def sparse(poly):
    return [(tuple((i,k) for i,k in enumerate(m) if k),a) for m,a in poly]


def evaluate(poly,x):
    return sum(a*prod(x[i]**k for i,k in support) for support,a in sparse(poly))


def evaluate_mod(poly,x,m):
    result = np.zeros(x.shape[0],dtype=np.int64)
    powers = (None,x,(x*x)%m)
    for supp,a in sparse(poly):
        term = a%m
        for i,k in supp:
            term = term*powers[k][:,i]%m
        result = (result+term)%m
    return result


@lru_cache(maxsize=512)
def gradient(poly):
    return tuple(tuple((tuple(e-(j==i) for j,e in enumerate(m)),m[i]*a)
                       for m,a in poly if m[i]) for i in range(7))


def linear_step(A,F,p,precision):
    """Complete pivoting over the valuation ring, with five chosen columns."""
    modulus = p**precision
    A = [[a%modulus for a in row]+[-f%modulus] for row,f in zip(A,F)]
    positions = list(range(7))
    pivot_orders = []
    for i in range(len(A)):
        v,r,c = min((valuation(A[r][c],p),r,c) for r in range(i,len(A)) for c in range(i,7))
        if v>=precision:
            return None
        pivot_orders.append(v)
        A[i],A[r] = A[r],A[i]
        positions[i],positions[c] = positions[c],positions[i]
        for row in A:
            row[i],row[c] = row[c],row[i]
        divisor = p**v
        inverse = pow(A[i][i]//divisor,-1,modulus)
        for j in range(i+1,len(A)):
            multiple = A[j][i]//divisor*inverse%modulus
            A[j] = [(a-multiple*b)%modulus for a,b in zip(A[j],A[i])]
    solution = [0]*7
    for i in reversed(range(len(A))):
        value = (A[i][-1]-sum(a*solution[positions[j]] for j,a in enumerate(A[i][:7]) if j>i))%modulus
        divisor = p**pivot_orders[i]
        if value%divisor:
            return None
        solution[positions[i]] = value//divisor*pow(A[i][i]//divisor,-1,modulus)%modulus
    return max(pivot_orders),solution


def square_in_ball(q,p,n):
    v = valuation(q,p)
    need = 3 if p==2 else 1
    if v+need>n or v%2:
        return False
    unit = q//p**v
    return unit%8==1 if p==2 else pow(unit%p,(p-1)//2,p)==1


def certificate(x,polys,p,precision=32):
    F = [evaluate(f,x) for f in polys]
    J = [[evaluate(g,x) for g in gradient(f)] for f in polys]
    pivots = linear_step(J,F,p,precision)
    if pivots is None:
        return None
    d,_ = pivots
    n = min(valuation(f,p) for f in F)
    if n<=2*d:
        return None
    reliable = min(n-d,precision-d)
    if any(valuation(a,p)>=reliable for a in x):
        return None
    for a,b in combinations(x,2):
        if valuation(a-b,p)>=reliable or not square_in_ball(1+a*b,p,reliable):
            return None
    return dict(x=x,precision=precision,residual_order=n,inverse_order=d)


def newton(x,model,original,p,precision=32):
    modulus = p**precision
    for _ in range(8):
        F = [evaluate(f,x) for f in model]
        J = [[evaluate(g,x) for g in gradient(f)] for f in model]
        step = linear_step(J,F,p,precision)
        if step is None:
            return None
        d,direction = step
        if min(valuation(f,p) for f in F)>=2*d+5:
            return certificate(x,original,p,precision)
        if min(valuation(t,p) for t in direction)<=d:
            return None
        x = [(a+b)%modulus for a,b in zip(x,direction)]


def scaled(poly,weights):
    orders = [valuation(a,2)+sum(e*w for e,w in zip(ex,weights)) for ex,a in poly]
    low = min(orders)
    return tuple((ex,(a//2**valuation(a,2))*2**(v-low)) for (ex,a),v in zip(poly,orders))


def weighted_row(key):
    from four_dyadic_verify import certify

    bs = blocks(key)
    original = [("R",b) for b in bs]
    model = [primitive(e) for e in vieta_system(bs)]
    polys = list(dict.fromkeys((*map(primitive,original),*model)))
    rng = np.random.default_rng(sum(key))
    unit_grid = np.array(list(product((1,3,5,7),repeat=7)),dtype=np.int64)
    pairs = list(combinations(range(7),2))

    def weight_vectors(lo,hi):
        def extend(w,available):
            if len(w)==7:
                if min(w)<0:
                    yield w
                return
            for a in available:
                rest = tuple(b for b in available if a+b not in (1,2) and (a+b>=0 or (a+b)%2==0))
                yield from extend((*w,a),rest)
        return np.array(list(extend((),tuple(range(lo,hi+1)))),dtype=np.int64)

    tested = 0
    last = -3
    for lo,hi in ((-2,4),(-4,6),(-6,8)):
        weights = weight_vectors(lo,hi)
        if last>=lo:
            weights = weights[(np.min(weights,axis=1)<last)|(np.max(weights,axis=1)>last_hi)]
        last,last_hi = lo,hi
        for poly in polys:
            e = np.array([es for es,_ in poly],dtype=np.int64)
            c = np.array([valuation(a,2) for _,a in poly],dtype=np.int64)
            positions = weights@e.T+c
            weights = weights[np.sum(positions==positions.min(axis=1)[:,None],axis=1)%2==0]
        rng.shuffle(weights)
        for w in weights[:1500]:
            w = tuple(map(int,w))
            normalized = [scaled(f,w) for f in polys]
            candidates = unit_grid
            for i,j in pairs:
                v = w[i]+w[j]
                if v>=3:
                    continue
                if v<0:
                    mask = (candidates[:,i]*candidates[:,j]+2**(-v))%8==1
                elif v==0:
                    mask = np.isin((1+candidates[:,i]*candidates[:,j])%8,(0,1,4))
                else:
                    continue
                candidates = candidates[mask]
            for f in normalized:
                if not len(candidates):
                    break
                candidates = candidates[evaluate_mod(f,candidates,8)==0]
            if not len(candidates):
                continue
            equations = [scaled(f,w) for f in model]
            for _ in range(24):
                v = (candidates[rng.integers(len(candidates))]+8*rng.integers(1,2**9,size=7)).tolist()
                tested += 1
                for _ in range(8):
                    F = [evaluate(f,v) for f in equations]
                    J = [[evaluate(g,v) for g in gradient(f)] for f in equations]
                    pivots = linear_step(J,F,2,48)
                    if pivots is None:
                        break
                    d,direction = pivots
                    if min(valuation(f,2) for f in F)>=2*d+6:
                        proof = certify(key,2,w,v,original)
                        if proof:
                            return dict(row=key_string(key),p=2,status="point",w=w,u=v,
                                        certificate=proof,tested_centres=tested)
                        break
                    if min(valuation(t,2) for t in direction)<=d:
                        break
                    v = [(x+dx)%2**48 for x,dx in zip(v,direction)]
    return dict(row=key_string(key),p=2,status="unresolved",tested_centres=tested)


def affine(job):
    key,p,levels = job
    bs = blocks(key)
    original = [primitive(("R",b)) for b in bs]
    model = [primitive(eq) for eq in vieta_system(bs)]
    all_polys = list(dict.fromkeys((*model,*original)))
    rng = np.random.default_rng(sum(key)+p)
    digits = np.array(list(product(range(p),repeat=7)),dtype=np.int64)
    parents = np.zeros((1,7),dtype=np.int64)
    modulus = 1
    counts = []
    exhaustive = True
    limit = 1536
    rec = dict(row=key_string(key),p=p,counts=counts)
    for _ in range(levels):
        old,modulus = modulus,p*modulus
        squares = np.zeros(modulus,dtype=bool)
        squares[np.arange(modulus,dtype=np.int64)**2%modulus] = True
        groups = []
        for sub in np.array_split(parents,max(1,(len(parents)+15)//16)):
            points = (sub[:,None,:]+old*digits[None,:,:]).reshape(-1,7)
            for f in all_polys:
                points = points[evaluate_mod(f,points,modulus)==0]
            for i,j in combinations(range(7),2):
                points = points[squares[(1+points[:,i]*points[:,j])%modulus]]
            groups.append(points)
        parents = np.concatenate(groups)
        counts.append([modulus,len(parents),exhaustive])
        if len(parents)==0:
            return rec|dict(status="affine_empty" if exhaustive else "unresolved")
        if old>1:
            rng.shuffle(parents)
            for row in parents[:96]:
                # Extra digits also move the two coordinates left free by Newton.
                point = (row+modulus*rng.integers(1,p**4,size=7)).tolist()
                proof = newton(point,model,original,p)
                if proof:
                    return rec|dict(status="point",certificate=proof)
        if len(parents)>limit:
            exhaustive = False
            parents = parents[:limit] if old>1 else parents[rng.choice(len(parents),limit,replace=False)]
    return rec|dict(status="unresolved")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--owner",default="regconf")
    parser.add_argument("--workers",type=int,default=3,choices=range(1,6))
    parser.add_argument("--replay",action="store_true")
    parser.add_argument("--weighted",action="store_true")
    args = parser.parse_args()
    dest = HERE/("five_mark_surface_padic_weighted.jsonl" if args.weighted else "five_mark_surface_padic.jsonl")
    if args.replay:
        for line in dest.read_text().splitlines():
            r = json.loads(line)
            if r["status"]!="point":
                continue
            key = tuple(map(int,r["row"].split(",")))
            proof = r["certificate"]
            if args.weighted:
                from four_dyadic_verify import certify
                assert certify(key,2,r['w'],r['u'],[("R",b) for b in blocks(key)])==proof,r['row']
                continue
            original = [primitive(("R",b)) for b in blocks(key)]
            assert certificate(proof["x"],original,r["p"],proof["precision"])==proof,r["row"]
        return
    keys = [key for key in surfaces() if key_string(key) in claimed(args.owner)]
    fn = affine
    jobs = [(key,p,depth) for key in keys for p,depth in ((2,8),(3,5))]
    if args.weighted:
        affine_results = map(json.loads,(HERE/'five_mark_surface_padic.jsonl').read_text().splitlines())
        points = {r['row'] for r in affine_results if r['p']==2 and r['status']=='point'}
        jobs = [key for key in keys if key_string(key) not in points]
        fn = weighted_row
    with dest.open("w") as stream, ProcessPoolExecutor(max_workers=args.workers) as pool:
        for future in as_completed([pool.submit(fn,job) for job in jobs]):
            result = future.result()
            print({k:v for k,v in result.items() if k!="certificate"},flush=True)
            print(json.dumps(result),file=stream,flush=True)


if __name__=="__main__":
    main()
