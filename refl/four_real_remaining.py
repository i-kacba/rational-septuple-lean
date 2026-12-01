"""Find and verify real Newton boxes for the five initially uncovered rows."""
import json
from itertools import product
from pathlib import Path
from exceptional_four_real import Q, equations, solve, certified_box

rows = ["0,560,600,601", "0,565,586,606", "0,595,601,606", "0,596,601,607", "315,561,569,603"]
dest = Path("four_real_remaining.json")
found = json.loads(dest.read_text()) if dest.exists() else {}
radius = Q(1, 2**150)
for t, index in product([Q(3,2), Q(1,3), Q(5), Q(1), Q(1,10), Q(3), Q(10), Q(7,3), Q(2,7)], range(7)):
    for key in rows:
        if key in found:
            continue
        eq = equations(tuple(map(int,key.split(","))))
        # This permutation makes the selected physical coordinate the fixed variable.
        perm = list(range(7))
        perm[0], perm[index] = perm[index], perm[0]
        eq = [(k, tuple(perm[i] for i in b) if k == "R" else
               tuple(tuple(perm[i] for i in pair) for pair in b)) for k,b in eq]
        box = solve(eq,t)
        if box:
            v = list(map(Q, box))
            assert certified_box(v,eq,radius)
            for k,b in eq:
                if k == "P":
                    from math import prod
                    ids=sum(b,())
                    assert abs(prod(v[i] for i in ids)-1) > 4*radius*max(abs(v[i])+radius for i in ids)**3
            found[key] = dict(permutation=perm, centre=box)
            dest.write_text(json.dumps(found, indent=1))
            print(key,index,t,flush=True)
    if len(found)==len(rows):
        break
print("certified real boxes",len(found),flush=True)
