from exceptional_four_scan import *
from superpositions import graph5,dkms_triples,permutations_to_seed,transform,VSET
from superpositions_weak import pieces
from itertools import combinations
from fractions import Fraction as Q
@lru_cache(None)
def representative(mark,blocks):
    g=permutations_to_seed(mark)[0];row=(GROUPS[mark[0]][0],*sorted((transform(ALL_MARKS[i],g) for i in blocks),key=IDS.get));return canon(row)
def main():
    allowed={tuple(k):c for k,c in json.loads(Path('exceptional_four_rank.json').read_text())};found={};stats=Counter()
    for line in Path('exceptional_four_127.dat').open():
        data=tuple(map(int,line.split()));p=data[0];vs=data[1:8];blocks=data[8:];r5=[ALL_MARKS[i][1] for i in blocks if i>=595];g=graph5(r5);marks=[('D',v,tuple(sorted(e))) for _,e,v in dkms_triples(g)]
        for m in GROUPS['P']:
            if set(m[2])<=g[m[1]] and pieces(vs,m[3])%p==0 and prod(vs[j] for pair in m[3] for j in pair)%p!=1:marks.append(m)
        for mark in marks:
            A,B,_,_=atom(mark);rest=[i for i in blocks if ALL_MARKS[i][1] not in A|B]
            for q in combinations(rest,3):
                k=representative(mark,q)
                if k not in allowed or (k,p) in found:continue
                row=(mark,*(ALL_MARKS[i] for i in q));J=jacobian(vs,row)
                if len(J)==6 and rank_mod(p,J)==6:found[k,p]=[vs,[IDS[mark],*q]]
    rows=[dict(key=k,C=c,primes={str(p):v for (j,p),v in found.items() if j==k}) for k,c in allowed.items()];print(Counter((ALL_MARKS[r['key'][0]][0],r['C'],bool(r['primes'])) for r in rows));Path('exceptional_four_local.json').write_text(json.dumps(rows))
if __name__=='__main__':
    from math import prod
    main()
