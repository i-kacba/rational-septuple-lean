"""Screen the 48 singleton rows for forced marks and constant two-edge products."""
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from flint import fmpz_mpoly,fmpz_mpoly_ctx
import json
from four_mark_priority import ROOT,tsv,census
from superpositions import ALL_MARKS,GROUPS,IDS,EDGES,atom,dkms_triples,graph5,transform,permutations_to_seed
from superpositions_weak import pieces,regular
from pathlib import Path
from math import gcd

D=ROOT/'disproof';R=ROOT/'refl'
def maps(key,labels):
    return {p for label in labels if ALL_MARKS[label][0]==ALL_MARKS[key[0]][0]
            for p in permutations_to_seed(ALL_MARKS[label])
            if sorted(IDS[transform(ALL_MARKS[i],p)] for i in labels)==list(key)}
def marks(xs,p):
    bs=[g for kind in ('4','5') for g in GROUPS[kind] if regular([xs[i] for i in g[1]])%p==0]
    graph=graph5([g[1] for g in bs if g[0]=='5'])
    return {IDS[g] for g in bs}|{IDS[g] for g in GROUPS['P'] if set(g[2])<=graph[g[1]] and not pieces(xs,g[3])%p}|{IDS[('D',v,tuple(sorted(ext)))] for _,ext,v in dkms_triples(graph)}
def main():
    keys={r['row'] for r in tsv(D/'four_mark_singleton_orbits.tsv')}
    local={tuple(rec['key']):rec['primes'] for name in ('exceptional_four_local','exceptional_multi_local') for rec in json.load(open(R/(name+'.json'))) if ','.join(map(str,rec['key'])) in keys}
    _,models,_,_=census(); targets={}
    ring=fmpz_mpoly_ctx.get(('k','r'))
    for row in tsv(D/'four_mark_priority.tsv'):
        if row['row'] not in keys:continue
        chart,_,fs=next(m for m in models[row['row']] if m[1]==row['model'])
        targets[row['row']]=(chart,row['open_factor_ids'],{tag:fmpz_mpoly(form.replace('U','k'),ring) for tag,form in fs.items()})
    all_products=sorted({tuple(sorted(e+f)) for e,f in combinations_with_replacement(EDGES,2)})
    qs={Fraction(a,b) for a in range(-25,26) for b in range(1,26) if a and gcd(a,b)==1}
    from math import prod
    out={}
    for key,places in sorted(local.items()):
        row=','.join(map(str,key));common=None;prods=None;used=set()
        chart,tag,fs=targets[row]
        for ps,(xs,labels) in places.items():
            p=int(ps);assert p>25
            actions=maps(key,labels);assert actions
            for action in actions:
                v=[xs[action.index(i)] for i in range(7)];
                if chart=='P':
                    P=v[3]*v[4]%p;Q=v[5]*v[6]%p
                    if not v[3] or (Q+1)%p==0:continue
                    k,r=v[5]*pow(v[3],-1,p)%p, (Q*P+2*Q+1)*pow(2*(1+Q),-1,p)%p
                    if (r*r-1-P)%p:continue
                else:
                    u,k,w=((1+v[i]*v[j])%p for i,j in [(4,5),(4,6),(5,6)])
                    if not (u*k*w)%p:continue
                    r=u if chart=='V' else (u*pow(w,-1,p)-1-u*pow(k,-1,p))*pow(2,-1,p)%p
                if {t for t,f in fs.items() if not int(f(k,r))%p}!={tag}:continue
                used.add(p);ms=marks(v,p);assert set(key)<=ms
                common=ms if common is None else common&ms
                if prods is None:prods={indices:qs for indices in all_products}
                prods={indices:frozenset(q for q in values if (prod(v[i] for i in indices)*q.denominator-q.numerator)%p==0) for indices,values in prods.items()}
                prods={k:s for k,s in prods.items() if s}
        if common is not None:
            prescribed=set(key);reg4=set();reg5=set()
            for i in key:
                a,b,*_=atom(ALL_MARKS[i]);reg4|=a;reg5|=b
            prescribed.update(IDS[('4',v)] for v in reg4);prescribed.update(IDS[('5',v)] for v in reg5)
            prescribed.update(IDS[('D',v,tuple(sorted(ext)))] for _,ext,v in dkms_triples(graph5(reg5)))
            extra=sorted(common-prescribed)
        else:extra=None
        candidates={','.join(map(str,k)):sorted(map(str,vals)) for k,vals in (prods or {}).items()} if prods is not None else None
        print(row,len(used),'extra',extra,'products',candidates,flush=True)
        out[row]=dict(primes=sorted(used),additional_marks=extra,constant_product_candidates=candidates)
    assert len(out)==48
    (D/'four_mark_singleton_guards.json').write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main()

