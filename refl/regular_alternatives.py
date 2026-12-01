"""Generate irregular signed third entries on split cubics and check fixed anchors."""
import argparse,json
from collections import Counter
from itertools import permutations,product
from pathlib import Path
from mw_search import p,Q,sq,sqrtq,small
from twisted_neighbours import finite_combinations
from twisted_extensions import cubic
from regular_hunt import signed_output


def test(a,b,stats,depth,bits):
    t=a*b; d=2*sqrtq((1-a*a)*(1-b*b))/(1-t*t)
    # The three linear roots for i = a,-a,b. Their marked coset contains ±d.
    E,h,point=cubic((a,-a,b)); base=point(Q(0))
    ds=[point(d),point(-d)]
    rank=p.ellrank(E,0,p([base,*ds]))
    gens=[p.ellmul(E,V,2) for V in rank[3]]
    # Incorporate marked differences even on fibres without PARI generators.
    if len(gens)<int(rank[0]): gens.extend(p.ellsub(E,V,base) for V in ds)
    if not gens: return
    tors=p.elltors(E); shifts=[p('[0]')]
    for T,k in zip(tors[2],tors[1]):
        shifts=[p.elladd(E,z,p.ellmul(E,T,2*j)) for z in shifts for j in range(int(k))]
    seen=set(); near=[]
    for V in finite_combinations(E,gens,depth):
        for sign in [1,-1]:
            W=p.elladd(E,base,V) if sign==1 else p.ellsub(E,base,V)
            for T in shifts:
                P=p.elladd(E,W,T)
                if len(P)!=2: continue
                c=-Q(str(P[0]))/h
                if c in seen or not c or abs(c)>=1 or abs(c) in (a,b,d) or not small(c,bits):continue
                seen.add(c);stats['irregular_candidates']+=1
                assert all(sq(1-i*c) for i in (a,-a,b))
                fourth=sq(1+b*c); selftest=sq(1-c*c)
                stats['extra_cross']+=fourth;stats['circle']+=selftest
                if selftest:
                    # Raw negative triangle (a,b,c) and all anchor matchings.
                    for k,u,v in [(a,b,c),(b,a,c),(c,a,b)]:
                        Vv=1-k*(u+v)+u*v
                        jpass=sq(Vv)
                        stats['fixed_tests']+=1
                        if jpass and (k-u)/(1-k*u)!=v:
                            stats['fixed_nondegenerate_constant']+=1
                            print('fixed',k,u,v,Vv,flush=True)
                if selftest and fourth:
                    stats['signed_sextuples']+=1
                    for s,q in product([1,-1],repeat=2):
                        result=signed_output(a,s*b,q*c)
                        if result:print('SEPTUPLE',result,flush=True)
                if selftest or fourth: near.append([str(c),selftest,fourth])
    if near:print(json.dumps(dict(a=str(a),b=str(b),near=near)),flush=True)


if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('count',type=int);pa.add_argument('depth',type=int);pa.add_argument('bits',type=int);args=pa.parse_args()
    rows=[]
    for fn in Path(__file__).parent.glob('regular_hunt_*.jsonl'):
        for l in fn.read_text().splitlines():
            r=json.loads(l)
            if r.get('kind')=='fibre':rows.append(tuple(Q(q) for q in r['seed']))
    rows=sorted(set(rows),key=lambda vs:max(q.denominator.bit_length() for q in vs))
    stats=Counter()
    for a,b in rows[:args.count]:
        test(a,b,stats,args.depth,args.bits);stats['fibres']+=1
        print(json.dumps(dict(kind='checkpoint',**stats)),flush=True)
    print(json.dumps(dict(kind='total',**stats)),flush=True)
