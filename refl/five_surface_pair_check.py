"""Independent exhaustive residue replay on the two smallest sieve primes."""
import json
from itertools import product,combinations
from pathlib import Path
from five_surface_product import regular

rows=json.loads(Path('five_surface_rows.json').read_text());rejection=json.loads(Path('five_surface_pair_residues.json').read_text())
for p in (5,7):
    sq={t*t%p for t in range(p)}
    for a,b in product(range(1,p),repeat=2):
        if a*b%p in sq or (1+a*b)%p not in sq:continue
        elems=[t for t in range(p) if (1+a*t)%p in sq and (1+b*t)%p in sq];hits=set()
        for tail in product(elems,repeat=5):
            x=(a,b,*tail)
            if any((1+i*j)%p not in sq for i,j in combinations(tail,2)):continue
            for k,bs in rows.items():
                if k not in hits and all(regular([x[t] for t in mark],1)%p==0 for _,mark in bs):hits.add(k)
        for k in rows:assert (k not in hits)==([a,b] in rejection[k].get(str(p),[]))
    print('exhaustive agreement at',p)
