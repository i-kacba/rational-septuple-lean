"""Reject whole rational fibres above two fixed coordinates using integral reductions."""
import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
from five_surface_search import program

def main(height):
    rows={k:[b for _,b in row] for k,row in json.loads(Path('five_surface_rows.json').read_text()).items()}
    lines=[]
    for k,bs in rows.items():
        steps=program(bs)
        suffix=[str(v) for j,parents,_ in steps for v in (j,bs.index(sorted([*parents,j])))]
        lines.append(' '.join([k,*[''.join(map(str,b)) for b in bs],*suffix]))
    primes=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59)
    rejects={k:{} for k in rows}
    for p in primes:
        out=subprocess.check_output(['./five_surface_pair_sieve',str(p)],text=True,input='\n'.join(lines)+'\n')
        for line in out.splitlines():
            k,pp,a,b=line.split();assert int(pp)==p
            rejects[k].setdefault(p,set()).add((int(a),int(b)))
        print(p,'empty residue fibres',sum(len(q.get(p,())) for q in rejects.values()),flush=True)
    vals=[(n,d) for d in range(1,height+1) for n in range(-height,height+1) if n and gcd(n,d)==1]
    residues={x:{p:x[0]*pow(x[1],-1,p)%p for p in primes if x[1]%p} for x in vals}
    pairs=0;excluded=Counter();sample={}
    for x in vals:
        if x[0]<0:continue
        for y in vals:
            if x==y:continue
            den=x[1]*y[1]; rad=(den+x[0]*y[0])*den
            if rad<=0 or isqrt(rad)**2!=rad:continue
            pairs+=1;res={p:(z,residues[y][p]) for p,z in residues[x].items() if p in residues[y]}
            for k,obstructions in rejects.items():
                bad=next((p for p,v in res.items() if v in obstructions.get(p,())),None)
                if bad:
                    excluded[k]+=1
                    sample.setdefault(k,[str(Fraction(*x)),str(Fraction(*y)),bad])
    table={k:{str(p):sorted(v) for p,v in sets.items()} for k,sets in rejects.items()}
    Path('five_surface_pair_residues.json').write_text(json.dumps(table,separators=(',',':'))+'\n')
    Path('five_surface_pair_counts.json').write_text(json.dumps(dict(height=height,pairs=pairs,primes=primes,excluded=excluded,example=sample),indent=2)+'\n')

if __name__=='__main__':main(int(sys.argv[1]))
