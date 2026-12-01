"""Exact regular extensions over bounded triples and iterated norms of fibres."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm
import json
import signal
import subprocess
import sys

from five_mark_census import live_pruning
from five_mark_surface_fibres import PHYSICAL, claimed, polynomials
from five_mark_surface_symmetric import heights, point_audit
from five_mark_surfaces import HERE, blocks, key_string, surfaces
from four_dyadic_model import terms
from superpositions_weak import regular, square


def structures(supports,degree):
    def paths(known,used,steps):
        if len(known)==7:
            if len(steps)==4:
                yield steps
            return
        for i,support in enumerate(supports):
            missing = support-known
            if i not in used and len(missing)==1:
                v = next(iter(missing))
                yield from paths(known|{v},used|{i},(*steps,(i,v)))
    for seed in combinations(range(7),3):
        for steps in paths(set(seed),set(),()):
            last = next(i for i in range(len(supports)) if all(i!=j for j,_ in steps))
            weights = [degree(i,v) for i,v in steps]
            rank = (sum(weights),tuple(len(supports[i]) for i,_ in steps),len(supports[last]))
            yield rank,seed,steps,last


def extend_root(x,block,v):
    poly = []
    for val in (0,1,-1):
        x[v] = Fraction(val)
        poly.append(regular([x[i] for i in block]))
    c,y,z = poly
    b = (y-z)/2
    a = (y+z)/2-c
    if not a:
        if b:
            return (-c/b,)
        # All coefficients can vanish for an R5 parent only on the radicand
        # boundary: its discriminant is 16 times the six parent radicands.
        assert c
        return ()
    d = b*b-4*a*c
    if not square(d):
        return ()
    r = Fraction(isqrt(d.numerator),isqrt(d.denominator))
    return tuple({(-b-r)/(2*a),(-b+r)/(2*a)})


@lru_cache(maxsize=1)
def rational_triples(H):
    vals = [v for v in heights(H) if v]
    edges = [set() for _ in vals]
    for i,a in enumerate(vals):
        for j in range(i+1,len(vals)):
            q = 1+a*vals[j]
            if q>0 and square(q):
                edges[i].add(j)
    out = []
    for i in range(len(vals)):
        for j in edges[i]:
            for k in edges[i]&edges[j]:
                if vals[j]>0:
                    # The middle entry changes sign under simultaneous negation.
                    out.append((vals[i],vals[j],vals[k]))
    return out


def search(H,keys):
    from itertools import permutations

    triples = rational_triples(H)
    print(H,len(triples),'triples up to global sign',flush=True)
    for key in keys:
        if key in live_pruning():
            continue
        bs = blocks(key)
        plans = sorted(structures(list(map(set,bs)),lambda i,v:2))
        if not plans:
            yield dict(row=key_string(key),status='no triangular chart')
            continue
        _,seed,steps,last = plans[0]
        x = [Fraction(0)]*7
        visited = [0]*5

        def finish(known,depth):
            visited[depth]+=1
            if depth==len(steps):
                if not regular([x[i] for i in bs[last]]):
                    yield tuple(x)
                return
            i,v = steps[depth]
            for root in extend_root(x,bs[i],v):
                if not root or any(root==x[j] or 1+root*x[j]<=0 or not square(1+root*x[j]) for j in known):
                    continue
                x[v] = root
                yield from finish((*known,v),depth+1)

        found = []
        for triple in triples:
            for ordered in permutations(triple):
                for i,v in zip(seed,ordered):
                    x[i] = v
                for xs in finish(seed,0):
                    assert all(not regular([xs[i] for i in b]) for b in bs)
                    reason,bad = point_audit(xs)
                    assert reason=='septuple' and not bad
                    found.append(list(map(str,xs)))
                    yield dict(row=key_string(key),status='septuple',values=found[-1])
                    return
        yield dict(row=key_string(key),status='complete',height=H,seed=seed,steps=steps,
                   closing=last,visited=visited,found=found)


def four_clique_search(H,keys,seed_records=None):
    from itertools import permutations

    from five_surface_search import bond, next_entries, Q, regular as checked_regular

    # First extend x0,x1,x2 by their regular fourth x3, then grow from five
    # known entries. Choose the extra bounded coordinate by the mark graph.
    routes = {}
    for key in keys:
        bs = blocks(key)
        assert (0,1,2,3) in bs
        for spare in (4,5,6):
            known = {0,1,2,3,spare}
            route = []
            while len(known)<7:
                moves = [(len(b),b,next(iter(set(b)-known))) for b in bs if len(set(b)-known)==1]
                if not moves:
                    break
                _,b,v = min(moves)
                route.append((v,tuple(i for i in b if i!=v),tuple(sorted(known))))
                known.add(v)
            if len(known)==7:
                routes[key] = (spare,route)
                break
    missing = set(keys)-routes.keys()
    for key in sorted(missing):
        yield dict(row=key_string(key),status='no four-clique chart')
    cores = set()
    cliques = 0
    if seed_records is None:
        exe = HERE.parent/'refl'/'five_surface_cliques'
        raw = subprocess.check_output([str(exe),str(H)],text=True)
        seed_records = (tuple(map(Q,line.split())) for line in raw.splitlines())
    for seed in seed_records:
        cliques += 1
        for a,b,c,z in permutations(seed):
            if a<0:
                continue
            for d in next_entries(tuple(sorted((a,b,c)))):
                if d and d not in (a,b,c,z) and all(bond(d,x) for x in (a,b,c,z)):
                    cores.add((a,b,c,d,z))
    print(H,cliques,'four-cliques',len(cores),'five-entry starts',flush=True)
    for key,(spare,route) in routes.items():
        if key in live_pruning():
            continue
        counts = [0]*3
        bs = blocks(key)

        def finish(x,depth):
            counts[depth]+=1
            if depth==len(route):
                if all(checked_regular([x[i] for i in b]) for b in bs):
                    vals = tuple(Fraction(str(q)) for q in x)
                    assert point_audit(vals)==('septuple',0)
                    yield vals
                return
            v,par,known = route[depth]
            for a in next_entries(tuple(sorted(x[i] for i in par))):
                if a and all(x[i]!=a and bond(x[i],a) for i in known):
                    x[v] = a
                    yield from finish(x,depth+1)

        for a,b,c,d,z in cores:
            x = [a,b,c,d,None,None,None]
            x[spare] = z
            for vals in finish(x,0):
                yield dict(row=key_string(key),status='septuple',values=list(map(str,vals)))
                return
        yield dict(row=key_string(key),status='complete',height=H,seed=(0,1,2,spare),
                   cliques=cliques,visited=counts,found=[])


def norm_probe(job):
    key,coordinate,value,prime,budget = job
    from flint import nmod_mpoly_ctx

    def expire(*_):
        raise TimeoutError

    signal.signal(signal.SIGALRM,expire)
    signal.alarm(budget)
    names = PHYSICAL.names()
    rec = dict(row=key_string(key),coordinate=coordinate,value=value,p=prime,trace=[])
    try:
        if key in live_pruning():
            return rec|dict(status='pruned')
        full = polynomials(key)
        original = [PHYSICAL.from_dict(dict(terms(("R",b)))) for b in blocks(key)]
        contexts = [full,original]
        candidates = []
        for i,F in enumerate(contexts):
            for rank,seed,steps,last in structures([{j for j,e in enumerate(f.degrees()) if e} for f in F],
                                                    lambda q,v:int(F[q].degrees()[v])):
                if coordinate in seed:
                    candidates.append((rank,i,seed,steps,last))
        if not candidates:
            return rec|dict(status='no triangular chart')
        _,i,seed,steps,last = min(candidates)
        rec.update(seed=seed,steps=steps,closing=last,vieta=i==0)
        F = [f.subs({names[coordinate]:value}) for f in contexts[i]]
        if prime:
            R = nmod_mpoly_ctx.get(names,prime)
            F = [R.from_dict({ij:int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
                              for ij,a in f.to_dict().items()}) for f in F]
        e = F[last]
        for j,axis in reversed(steps):
            if e and e.degrees()[axis]>0:
                other = F[j]
                dims = [int(a*other.degrees()[axis]+b*e.degrees()[axis]) for a,b in zip(e.degrees(),other.degrees())]
                if sum(dims)-dims[axis]>500:
                    return rec|dict(status='degree budget',next_bound=dims)
                e = e.resultant(F[j],names[axis])
            rec['trace'].append([axis,list(map(int,e.degrees())),len(e)])
        if not e:
            return rec|dict(status='zero norm')
        rec['factors'] = [(list(map(int,f.degrees())),str(f),int(m)) for f,m in e.factor()[1]]
        return rec|dict(status='complete')
    except TimeoutError:
        return rec|dict(status='timeout')
    finally:
        signal.alarm(0)


def genus_probe(job):
    key,coordinate,value,seed,ix,poly,degree = job
    from flint import fmpq_mpoly
    from four_branch import absolute
    from four_genus_bound import R, bound

    remain = tuple(i for i in seed if i!=coordinate)
    f = fmpq_mpoly(poly,PHYSICAL)
    denominator = lcm(*(int(a.denominator) for a in f.coeffs()))
    F = R.from_dict({tuple(k[i] for i in remain):a*denominator for k,a in f.to_dict().items()})
    rec = dict(row=key,coordinate=coordinate,value=value,seed=seed,factor=ix,bidegree=degree)
    b = bound(str(F))
    if b is None:
        return rec|dict(status='no discriminant')
    witness = 'smooth rational point' if any(not F(a,b) and (F.derivative('k')(a,b) or F.derivative('r')(a,b))
                                            for a in range(-4,5) for b in range(-4,5)) else absolute(str(F))
    p,simple = b['simple_branch_residue']
    n = gcd(*degree) if not witness else 1
    # Conjugate geometric components have equal projection degrees and each
    # gets the same number of simple branch values over characteristic zero.
    excess = simple-2*b['ordinate_degree']
    floor = 0 if excess<0 else 1+(excess+2*n-1)//(2*n)
    return rec|dict(status='complete',genus_lower_each=floor,
                    branch_data=b,absolute_certificate=witness)


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--owner',default='regconf')
    ap.add_argument('--height',type=int,default=40)
    ap.add_argument('--norm',action='store_true')
    ap.add_argument('--genus',action='store_true')
    ap.add_argument('--four-cliques',action='store_true')
    ap.add_argument('--prime',type=int,default=0)
    ap.add_argument('--workers',type=int,default=3,choices=range(1,6))
    ap.add_argument('--budget',type=int,default=35)
    ap.add_argument('--coordinates',type=int,nargs='+',default=[0,1,6])
    args = ap.parse_args()
    keys = [k for k in surfaces() if key_string(k) in claimed(args.owner)]
    name = 'norm' if args.norm else 'genus_bounds' if args.genus else 'four_cliques' if args.four_cliques else 'height'
    with (HERE/f'five_mark_surface_{name}_{args.owner}.jsonl').open('w') as stream:
        if args.norm or args.genus:
            with ProcessPoolExecutor(max_workers=args.workers) as pool:
                if args.norm:
                    jobs = [(key,i,2,args.prime,args.budget) for key in keys for i in args.coordinates]
                    fn = norm_probe
                else:
                    rows = map(json.loads,(HERE/f'five_mark_surface_norm_{args.owner}.jsonl').read_text().splitlines())
                    jobs = [(r['row'],r['coordinate'],r['value'],r['seed'],i,poly,[degree[k] for k in r['seed'] if k!=r['coordinate']])
                            for r in rows if r['coordinate'] in args.coordinates for i,(degree,poly,_) in enumerate(r.get('factors',[]))
                            if max(degree)>3]
                    fn = genus_probe
                for future in as_completed([pool.submit(fn,j) for j in jobs]):
                    r = future.result()
                    print({k:v if k!='factors' else [f[0] for f in v] for k,v in r.items()},flush=True)
                    print(json.dumps(r),file=stream,flush=True)
        else:
            find = four_clique_search if args.four_cliques else search
            for r in find(args.height,keys):
                print(r,flush=True)
                print(json.dumps(r),file=stream,flush=True)
                if r['status']=='septuple':
                    subprocess.run([sys.executable,'../lean/make_submission.py',*r['values'],
                                    '--out','FiveMarkSurfaceSubmission.lean'],check=True)
