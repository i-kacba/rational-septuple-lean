"""Certify independent elliptic differentials in four-entry product pencils."""
from collections import Counter
import argparse
from itertools import combinations
import json
import subprocess
import sys

from five_mark_surface_fibres import claimed
from five_mark_surfaces import HERE, blocks, key_string, surfaces
from five_surface_product import product_fibre
from superpositions_weak import regular


def build(key, witnesses):
    bs = blocks(key)
    assert set(witnesses)
    pool = []
    for prime,x in witnesses.items():
        p = int(prime)
        assert all(not regular([x[i] for i in b])%p for b in bs)
        assert all(pow((1+a*b)%p,(p-1)//2,p)==1 for a,b in combinations(x,2))
        tested = {''.join(map(str,f)):v for f in combinations(range(7),4)
                  if (v:=product_fibre(x,bs,f,p)) is not None}
        score = sum(t['rank']==3 for t in tested.values())
        pool.append((score,p,x,tested))
        if score==35:
            break
    score,p,x,tests = max(pool,key=lambda t:t[0])
    return dict(row=key_string(key),prime=p,x=x,certificates=tests,
                ranks=dict(Counter(v['rank'] for v in tests.values())))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--elliptic',type=int)
    args = ap.parse_args()
    keys = [k for k in surfaces() if key_string(k) in claimed('regconf')]
    if args.elliptic:
        elliptic_search(keys,args.elliptic)
        return
    witnesses = json.loads((HERE/'five_mark_surface_modular.json').read_text())
    output = HERE/'five_mark_surface_products.jsonl'
    with output.open('w') as stream:
        for key in keys:
            data = build(key,witnesses[key_string(key)])
            print(data['row'],data['ranks'],flush=True)
            print(json.dumps(data),file=stream,flush=True)


def elliptic_search(keys,height):
    from cypari2 import Pari
    from five_mark_surface_symmetric import heights
    from five_mark_surface_triangular import four_clique_search
    from five_surface_elliptic import points
    from five_surface_search import Q, bond, square_root

    p = Pari()
    p.default('nbthreads',1)
    p.allocatemem(64<<20,400<<20,silent=True)
    seeds = set()
    output = HERE/'five_mark_surface_elliptic.jsonl'
    with output.open('w') as stream:
        for M in heights(height):
            if M in (0,1):
                continue
            m = Q(str(M))
            roots,stats = points(p,m,10**8)
            count = 0
            for u,v,w in combinations(sorted(roots),3):
                if not (a:=square_root(u*v*w/m)):
                    continue
                x = (a,u/a,v/a,w/a)
                if len(set(x))==4 and all(bond(i,j) for i,j in combinations(x,2)):
                    count += 1
                    seeds.add(tuple(sorted(x)))
            print(json.dumps(dict(M=str(M),**stats,quadruples=count)),file=stream,flush=True)
        for r in four_clique_search(height,keys,seed_records=sorted(seeds)):
            print(json.dumps(r),file=stream,flush=True)
            print(r,flush=True)
            if r['status']=='septuple':
                subprocess.run([sys.executable,'../lean/make_submission.py',*r['values'],
                                '--out','FiveMarkSurfaceSubmission.lean'],check=True)


if __name__=='__main__':
    main()
