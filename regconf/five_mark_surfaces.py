"""Local certificates for the ordinary five-mark surfaces."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
import sympy as sp

from five_mark_census import HERE, REFL, live_pruning
from exceptional_four_real import equations, fn
from six_block_modular import rank_mod
from superpositions import ALL_MARKS, ALL_PERMS, GROUPS, IDS, transform
from superpositions_weak import generated_seeds, grad_regular, regular, smooth_guard, square


def surfaces():
    pruned = live_pruning()
    data = json.loads((HERE/"five_mark_census.json").read_text())
    return [tuple(r["key"]) for r in data if r["D"]==2 and not r["excluded"] and tuple(r["key"]) not in pruned]


def blocks(key):
    marked = equations(key)
    assert len(marked)==5 and all(k=="R" for k,_ in marked)
    return [b for _,b in marked]


def key_string(key):
    return ",".join(map(str,key))


def modular(keys, maxprime):
    # A sorted residue set can realize any relabelling of a five-mark key.
    lookup = defaultdict(dict)
    for key in keys:
        marks = [ALL_MARKS[i] for i in key]
        for perm in ALL_PERMS:
            support = tuple(sorted(IDS[transform(m,perm)] for m in marks))
            lookup[support].setdefault(key,perm)
    tests = {k:blocks(k) for k in keys}
    found = defaultdict(dict)
    with TemporaryDirectory(dir=HERE) as name:
        exe = Path(name)/"guarded-cliques"
        subprocess.run(["c++","-O3","-std=c++20",str(REFL/"exceptional_four_mod.cpp"),"-o",str(exe)],check=True)
        with subprocess.Popen([str(exe),str(maxprime)],text=True,stdout=subprocess.PIPE) as run:
            for line in run.stdout:
                p,*data = map(int,line.split())
                xs,marks = data[:7],data[7:]
                for support in combinations(marks,5):
                    for key,perm in lookup.get(support,{}).items():
                        if str(p) in found[key_string(key)]:
                            continue
                        x = [xs[perm[i]] for i in range(7)]
                        bs = tests[key]
                        if rank_mod(p,[grad_regular(x,b) for b in bs])!=5:
                            continue
                        assert all(regular([x[i] for i in b])%p==0 for b in bs)
                        assert all(pow((1+a*b)%p,(p-1)//2,p)==1 for a,b in combinations(x,2))
                        found[key_string(key)][str(p)] = x
            if run.wait():
                raise RuntimeError(f"guarded cliques exited {run.returncode}")
    return found


def derivative(x,bs,free):
    return [[grad_regular(x,b)[i] for i in free] for b in bs]


def real_certificate(x,bs,free):
    F = [regular([x[i] for i in b]) for b in bs]
    J = sp.Matrix(derivative(x,bs,free))
    if not J.det():
        return False
    inv = J.inv()
    radius = Q(1,2**140)
    N = max(sum(abs(a) for a in row) for row in inv.tolist())
    M = max(1,*(abs(a)+radius for a in x))
    # The sum of the absolute second-derivative coefficients for a block
    # is below 10,000, and all second derivatives have degree at most eight.
    return (N*max(map(abs,F))<radius/2 and N*10000*M**8*radius<Q(1,2)
            and all(abs(a)>radius for a in x)
            and all(abs(a-b)>2*radius and 1+a*b>2*M*radius+radius**2
                    for a,b in combinations(x,2)))


def refine_real(x,bs,free):
    x = [Q(float(a)).limit_denominator(10**12) for a in x]
    B = 2**220
    for _ in range(4):
        F = [regular([x[i] for i in b]) for b in bs]
        J = sp.Matrix(derivative(x,bs,free))
        if not J.det():
            return None
        step = J.inv()*sp.Matrix(F)
        for i,v in zip(free,step):
            x[i] = Q(round((x[i]-Q(v))*B),B)
    return list(map(str,x)) if real_certificate(x,bs,free) else None


def real_sample(key):
    rng = np.random.default_rng(sum(key))
    bs = blocks(key)
    N = 64
    for fixed in ((0,1),(0,3),(1,4),(2,5),(3,6)):
        free = [i for i in range(7) if i not in fixed]
        for anchors in ((0.5,2),(0.5,1.25),(1.25,-0.25),(-0.2,0.3),(2,3)):
            x = rng.uniform(-0.6,4,(7,N))
            x[list(fixed)] = np.array(anchors)[:,None]
            for _ in range(52):
                residual,rows = [],[]
                for b in bs:
                    f,*g = fn(len(b))(*(x[i] for i in b))
                    residual.append(np.broadcast_to(f,(N,)))
                    rows.append([np.broadcast_to(g[b.index(i)],(N,)) if i in b else np.zeros(N) for i in free])
                F,A = np.array(residual).T,np.array(rows).transpose(2,0,1)
                stable = np.abs(np.linalg.det(A))>1e-13
                step = np.zeros_like(F)
                if stable.any():
                    step[stable] = np.linalg.solve(A[stable],F[stable,:,None])[:,:,0]
                for j in np.flatnonzero(stable & (np.max(np.abs(F),axis=1)<1e-7)):
                    v = x[:,j]
                    if min(map(abs,v))<1e-6 or any(abs(a-b)<1e-6 or 1+a*b<1e-6 for a,b in combinations(v,2)):
                        continue
                    center = refine_real(v,bs,free)
                    if center:
                        print(key_string(key),"real witness",fixed,flush=True)
                        return key,dict(center=center,free=free)
                x[free] -= (step/np.maximum(1,np.max(np.abs(step),axis=1)/2)[:,None]).T
                bad = ~stable | (np.max(np.abs(x),axis=0)>200)
                x[np.ix_(free,bad)] = rng.uniform(-0.6,4,(5,int(bad.sum())))
    print(key_string(key),"real unresolved",flush=True)
    return key,None


def boundary(keys):
    catalogue = [(str(name),x) for name,x in generated_seeds(deep=True)]
    path = HERE/'five_mark_surface_symmetric.json'
    if path.exists():
        symmetric = json.loads(path.read_text())['search']['lifts']
        catalogue[:0] = [('symmetric fibres',tuple(map(Q,r['values']))) for r in symmetric]
    catalogue[:0] = [('regular zero extension',x) for x in ((Q(0),)*6+(Q(2),),(Q(0),)*5+(Q(2),Q(4)))]
    # Allow extra copies of strong entries as well as a fifth or sixth zero.
    for source,xs in list(catalogue[:33]):
        base = tuple(sorted(set(xs)-{0}))
        if len(base)>6:
            continue
        fillers = (Q(0),*(a for a in base if square(1+a*a)))
        for extra in combinations_with_replacement(fillers,7-len(base)):
            catalogue.append((source,base+extra))
    layouts = {}
    for k in keys:
        marks = [ALL_MARKS[i] for i in k]
        layouts[k] = {}
        for perm in ALL_PERMS:
            picked = sum(1<<(IDS[transform(m,perm)]-560) for m in marks)
            layouts[k].setdefault(picked,perm)
    possible = [m for name in ('4','5') for m in GROUPS[name]]
    out = {}
    checked = set()
    for source,xs in catalogue:
        xs = tuple(sorted(xs))
        if xs in checked or any(1+a*b<=0 or not square(1+a*b) for a,b in combinations(xs,2)):
            continue
        checked.add(xs)
        compatible = sum(1<<i for i,(_,b) in enumerate(possible) if not regular([xs[j] for j in b]))
        if compatible.bit_count()<5:
            continue
        for key in list(layouts):
            marks = [ALL_MARKS[i] for i in key]
            for mask,perm in layouts[key].items():
                if mask&compatible!=mask:
                    continue
                x = [xs[perm[i]] for i in range(7)]
                assert all(not regular([x[j] for j in b]) for b in blocks(key))
                proof = smooth_guard(x,marks)
                if proof:
                    out[key_string(key)] = dict(center=list(map(str,x)),source=source,rank_prime=proof[0])
                    print(key_string(key),source,out[key_string(key)]['center'],flush=True)
                    del layouts[key]
                    break
    print('rational weak centres checked',len(checked),flush=True)
    return out


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("mode",choices=("real","modular","boundary"))
    args.add_argument("--maxprime",type=int,default=127,choices=range(3,128))
    args.add_argument("--workers",type=int,choices=range(1,6),default=3)
    opts = args.parse_args()
    keys = surfaces()
    if opts.mode=="modular":
        result = modular(keys,opts.maxprime)
    elif opts.mode=="boundary":
        result = boundary(keys)
    else:
        with ProcessPoolExecutor(max_workers=opts.workers) as pool:
            result = {key_string(key):v for key,v in pool.map(real_sample,keys) if v}
    (HERE/f"five_mark_surface_{opts.mode}.json").write_text(json.dumps(result,indent=1)+"\n")
    print(opts.mode,len(result),"rows of",len(keys),flush=True)


if __name__=="__main__":
    main()
