from exceptional_four_local import *
from superpositions_weak import degree_three
from math import prod
def main():
    allowed={tuple(k):c for k,c,d in json.loads(Path('exceptional_multi_rows.json').read_text())};found={};cache={}
    for line in Path('exceptional_four_127.dat').open():
        data=tuple(map(int,line.split()));p=data[0];vs=data[1:8];blocks=data[8:];r5=[ALL_MARKS[i][1] for i in blocks if i>=595];g=graph5(r5);heads=[('D',v,tuple(sorted(e))) for _,e,v in dkms_triples(g)]
        for m in GROUPS['P']:
            if set(m[2])<=g[m[1]] and pieces(vs,m[3])%p==0 and prod(vs[j] for pair in m[3] for j in pair)%p!=1:heads.append(m)
        if len(heads)<2:continue
        for h in combinations(sorted(heads,key=IDS.get),2):
            induced=set().union(*(A|B for m in h for A,B,_,_ in [atom(m)]))
            for extras in combinations([i for i in blocks if ALL_MARKS[i][1] not in induced],2):
                row=(*h,*(ALL_MARKS[i] for i in extras));ids=tuple(map(IDS.get,row))
                if ids not in cache:cache[ids]=canon(row)
                k=cache[ids]
                if k not in allowed or (k,p) in found:continue
                J=jacobian(vs,row)
                if len(J)==6 and rank_mod(p,J)==6:found[k,p]=[vs,ids]
    rows=[dict(key=k,C=c,primes={str(p):v for (j,p),v in found.items() if j==k}) for k,c in allowed.items()];print(Counter((r['C'],bool(r['primes'])) for r in rows));Path('exceptional_multi_local.json').write_text(json.dumps(rows))
if __name__=='__main__':main()
