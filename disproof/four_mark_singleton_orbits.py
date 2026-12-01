"""Recognize isomorphic required regular blocks and Piezas pair equations in the 48 round-eight rows."""
import csv
from collections import defaultdict
from itertools import permutations

from four_mark_priority import ROOT, tsv
from exceptional_four_real import equations

TARGET=ROOT/'disproof/four_mark_singleton_orbits.tsv'

def signature(eqs,perm):
    return tuple(sorted((kind, tuple(sorted(perm[i] for i in block)) if kind=='R' else
                         tuple(sorted(tuple(sorted(perm[i] for i in edge)) for edge in block)))
                        for kind,block in eqs))

def main():
    if TARGET.exists():
        keys=[r['row'] for r in tsv(TARGET)]
    else:
        keys=[r['row'] for r in tsv(ROOT/'disproof/four_mark_priority.tsv') if r['open_in_best_model']=='1']
    assert len(set(keys))==len(keys)==48
    eq={k:equations(tuple(map(int,k.split(',')))) for k in keys}
    unit=tuple(range(7))
    index={signature(e,unit):k for k,e in eq.items()}
    assert len(index)==len(keys)
    actions=list(permutations(unit))
    orbits=[]
    seen=set()
    preferred=['315,579,595,610','315,579,595,612','315,316,560,579']
    for rep in dict.fromkeys(preferred+sorted(keys)):
        if rep in seen:continue
        matched={}
        for perm in actions:
            key=index.get(signature(eq[rep],perm))
            if key and key not in matched:matched[key]=perm
        assert rep in matched and not seen.intersection(matched)
        seen.update(matched);orbits.append((rep,matched))
    with TARGET.open('w') as stream:
        out=csv.writer(stream,delimiter='\t',lineterminator='\n')
        out.writerow(('row','representative','orbit_size','representative_labels_in_row_order'))
        for rep,group in sorted(orbits,key=lambda pair:(-len(pair[1]),pair[0])):
            for key,perm in sorted(group.items()):
                out.writerow((key,rep,len(group),','.join(map(str,perm))))
            if len(group)>1: print(rep,sorted(group),flush=True)
    print(len(keys),'rows,',len(orbits),'distinct marked configurations')
if __name__=='__main__':main()

