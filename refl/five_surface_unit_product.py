"""Search the singular product fibre abce=1 by its three Pythagorean parameters."""
import json
import subprocess
import sys
from itertools import combinations,permutations
from math import gcd,isqrt
from pathlib import Path
from five_surface_search import Q,bond,next_entries,program,regular

def main(H):
    rows={k:[b for _,b in row] for k,row in json.loads(Path('five_surface_rows.json').read_text()).items()};routes={k:program(bs) for k,bs in rows.items()}
    slopes=[Q(n,d) for n in range(1,H+1) for d in range(1,H+1) if gcd(n,d)==1 and isqrt(n*n+d*d)**2==n*n+d*d]
    started=0;cores=set();counts={k:0 for k in rows}
    for s,t,u in combinations(slopes,3):
        a=s*t*u
        for b,c,e in permutations((s*s/a,t*t/a,u*u/a)):
            if len({a,b,c,e})!=4:continue
            assert a*b*c*e==1 and all(bond(x,y) for x,y in combinations((a,b,c,e),2));started+=1
            for d in next_entries(tuple(sorted((a,b,c)))):
                if d and d not in (a,b,c,e) and all(bond(x,d) for x in (a,b,c,e)):cores.add((a,b,c,d,e))
    for k,steps in routes.items():
        def finish(vals,n):
            if n==3:
                if all(regular([vals[i] for i in b]) for b in rows[k]):
                    assert len(set(vals))==7 and all(vals) and all(bond(x,y) for x,y in combinations(vals,2));counts[k]+=1
                    print('SEPTUPLE',list(map(str,vals)),flush=True)
                    subprocess.run([sys.executable,'../lean/make_submission.py',*map(str,vals),'--out','FiveSurfaceSubmission.lean'],check=True)
                return
            j,par,known=steps[n]
            for x in next_entries(tuple(sorted(vals[i] for i in par))):
                if x and all(x!=vals[i] and bond(x,vals[i]) for i in known):vals[j]=x;finish(vals,n+1)
        for core in cores:finish([*core,None,None],1)
    print(json.dumps(dict(H=H,parameters=len(slopes),labelled_boards=started,first_completions=len(cores),septuples=counts)),flush=True)

if __name__=='__main__':main(int(sys.argv[1]))
