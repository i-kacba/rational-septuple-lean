"""Find smooth rational weak centres in distinct sign classes of each surface."""
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations as choose,combinations_with_replacement,permutations
from pathlib import Path
from flint import nmod_mat as Mat
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from superpositions_weak import generated_seeds,square
from five_surface_signs import signature,gradient,regular,EDGES

def candidates():
    yield from (tuple(map(Fraction,x)) for x in ((0,0,0,0,0,0,2),(0,0,0,0,0,2,4)))
    centres=json.loads(Path('../regconf/five_mark_surface_boundary.json').read_text())
    pool=[r['center'] for r in centres.values()]
    pool += [r['values'] for r in json.loads(Path('../regconf/five_mark_surface_symmetric.json').read_text())['search']['lifts']]
    pool += [r['x'] for r in map(json.loads,Path('five_surface_weak.jsonl').read_text().splitlines())]
    for q in pool:
        base=sorted(set(map(Fraction,q))-{0});opts=[0,*[a for a in base if square(1+a*a)]]
        for added in combinations_with_replacement(opts,7-len(base)):yield (*base,*added)
    for _,q in generated_seeds(deep=True):yield q
    from five_surface_weak import controls
    yield from controls()

def main():
    rows={k:[b for _,b in row] for k,row in json.loads(Path('five_surface_rows.json').read_text()).items()}
    marks=[*choose(range(7),4),*choose(range(7),5)];idx={b:i for i,b in enumerate(marks)};lookup=defaultdict(list)
    for key,bs in rows.items():
        for I in permutations(range(7)):
            T=tuple(sorted(idx[tuple(sorted(I[i] for i in b))] for b in bs));lookup[T].append((key,I))
    seen=set();tags=defaultdict(set);checked=set()
    for vals in candidates():
        vals=tuple(sorted(map(Fraction,vals)));
        if vals in seen or any(1+a*b==0 for a,b in choose(vals,2)):continue
        seen.add(vals)
        p=next(p for p in (101,103,107,109,113,127,131,137,139,149,151,157,163,167,173) if all(t.denominator%p for t in vals) and all((1+a*b).numerator%p for a,b in choose(vals,2)))
        x=[v.numerator*pow(v.denominator,-1,p)%p for v in vals]
        good=[j for j,b in enumerate(marks) if regular([x[i] for i in b],1)%p==0];exact={}
        for c in choose(good,5):
            if c not in lookup:continue
            for j in c:
                if j not in exact:exact[j]=not regular([vals[i] for i in marks[j]],1)
            if not all(exact[j] for j in c):continue
            for key,I in lookup[c]:
                bs=rows[key];q=tuple(vals[i] for i in I)
                if (key,q) in checked:continue
                checked.add((key,q));z=[x[i] for i in I]
                for sign in (-1,1):
                    xx=[sign*t%p for t in z];tag=signature(xx,bs,p)
                    if tag in tags[key]:continue
                    J=[gradient(xx,b) for b in bs];
                    if Mat(J,p).rank()!=5:continue
                    gs=[[int(j==i) for j in range(7)] for i,t in enumerate(q) if not t]+[[int(j==i)-int(j==l) for j in range(7)] for i,l in EDGES if q[i]==q[l]]
                    if any(Mat(J+[g],p).rank()!=6 for g in gs):continue
                    assert all(square(1+a*b) for a,b in choose(q,2));tags[key].add(tag)
                    print(json.dumps(dict(row=key,tag=tag,p=p,x=list(map(str,[sign*t for t in q])))),flush=True)
    print(json.dumps(dict(seeds=len(seen),checked=len(checked))),flush=True)

if __name__=='__main__':main()
