"""Match five regular blocks against weak rational seven-tuples and test tangent guards."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from superpositions_weak import catalog, regular, square, smooth_guard

blocks=[*combinations(range(7),4),*combinations(range(7),5)]
indices={b:i for i,b in enumerate(blocks)}
p=1009


@lru_cache(maxsize=131072)
def mod(q):
    return q.numerator*pow(q.denominator,-1,p)%p


def controls():
    for name,q in catalog():
        if any(1+a*b==0 for a,b in combinations(q,2)):continue
        yield (Fraction(0),*q)
        for n in (4,5):
            for core in combinations(q,n):
                choices=[Fraction(0),*[x for x in core if square(1+x*x)]]
                for tail in combinations_with_replacement(choices,7-n):yield core+tail
    with subprocess.Popen(['./five_surface_cliques','85'],text=True,stdout=subprocess.PIPE) as solver:
        for line in solver.stdout:
            core=tuple(map(Fraction,line.split()))
            if core[0]<0 and all(x<0 for x in core):continue
            for n in (3,4):
                for q in combinations(core,n):
                    choices=[Fraction(0),*[x for x in q if square(1+x*x)]]
                    for tail in combinations_with_replacement(choices,7-n):yield q+tail
        assert solver.wait()==0


def main():
    source=json.loads(Path('five_surface_rows.json').read_text())
    need={x['row'] for x in map(json.loads,Path('five_surface_places.jsonl').read_text().splitlines()) if not x['place']}
    lookup=defaultdict(list)
    for k in need:
        for perm in permutations(range(7)):
            ids=tuple(sorted(indices[tuple(sorted(perm[j] for j in b))] for _,b in source[k]))
            lookup[ids].append((k,perm))
    done=set();seen=set()
    for vals in controls():
        vals=tuple(sorted(vals))
        if vals in seen or any(t.denominator%p==0 for t in vals):continue
        seen.add(vals)
        small=[mod(x) for x in vals]
        active=[i for i,b in enumerate(blocks) if regular([small[j] for j in b])%p==0]
        for group in combinations(active,5):
            if group not in lookup:continue
            if all(k in done for k,perm in lookup[group]):continue
            if any(regular([vals[i] for i in blocks[m]]) for m in group):continue
            for k,perm in lookup[group]:
                if k in done:continue
                x=[vals[j] for j in perm]
                marks=[(a,tuple(b)) for a,b in source[k]]
                matched=smooth_guard(x,marks)
                if matched:
                    assert all(1+a*b and square(1+a*b) for a,b in combinations(x,2))
                    print(json.dumps(dict(row=k,x=list(map(str,x)),minor_prime=matched[0])),flush=True)
                    done.add(k)
            if done==need:return
    print(json.dumps(dict(seeds=len(seen),unresolved=sorted(need-done))),flush=True)


if __name__=='__main__':main()
