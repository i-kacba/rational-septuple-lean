"""Read the 27 controls in atlas labels with the missing edge fg."""
import csv
from fractions import Fraction
from itertools import combinations,permutations
import json
from math import isqrt,prod
from pathlib import Path

SOURCE=Path(__file__).resolve().parents[1]/'nearfam'
EDGES=list(combinations(range(7),2))
QUARTETS=[v for v in combinations(range(7),4) if not {5,6}<=set(v)]

def regular(x):
    s=[0]*7;s[0]=1
    for a in x:
        for i in range(6,0,-1):s[i]+=a*s[i-1]
    return (s[1]-s[5])**2-4*(1+s[6])*(1+s[2]+s[4]+s[6])

def square(q):
    return q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator

def controls():
    data={r['id']:r for r in json.loads((SOURCE/'census.json').read_text())}
    for row in csv.DictReader((SOURCE/'atlas.tsv').open(),delimiter='\t'):
        kind=int(row['type'])
        if kind not in (26,47,52):continue
        bs=[tuple(ord(t)-97 for t in s) for col in ('R3','R4','R5','P6') for s in row[col].split(',') if s]
        for ident in map(int,row['census_ids'].split(',')):
            rec=data[ident];miss=tuple(rec['failures'][0]);rest=sorted(set(range(7))-set(miss));xs=list(map(Fraction,rec['entries']))
            old={tuple(b) for col in ('R3','R4','R5','P6') for b in rec['structure'][col]}
            order=next(I for perm in permutations(rest) for tail in (miss,miss[::-1]) if (I:=perm+tail) and {tuple(sorted(I[i] for i in bb)) for bb in bs}==old)
            x=[xs[i] for i in order];assert [e for e in EDGES if not square(1+x[e[0]]*x[e[1]])]==[(5,6)]
            assert not any(regular([x[i] for i in b]) for b in bs)
            yield kind,ident,bs,x

if __name__=='__main__':
    for k,i,bs,x in controls():print(json.dumps(dict(type=k,id=i,marks=bs,x=list(map(str,x)),last=str(1+x[5]*x[6]))))
