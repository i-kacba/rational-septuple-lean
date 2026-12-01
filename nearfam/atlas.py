from collections import defaultdict
from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
import csv
import json
import sympy as sy

DIR = Path(__file__).resolve().parent
EDGE = list(combinations(range(7),2))
EDGEBIT = {e: 1 << i for i,e in enumerate(EDGE)}
PRIME = 1000003


def jrows(poly, xs):
    return [sum((eval_mod(coefficient) * product_mod(pow(x,e,PRIME) for x,e in zip(xs,exponents)))%PRIME
                for exponents,coefficient in gradient) % PRIME for gradient in poly]


def product_mod(values):
    out=1
    for x in values:
        out=out*x%PRIME
    return out


def eval_mod(q):
    return int(q.numerator)*pow(int(q.denominator),-1,PRIME)%PRIME


def rankmod(matrix):
    rows = [list(row) for row in matrix]
    n = 0
    for j in range(7):
        k = next((k for k in range(n,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[n],rows[k] = rows[k],rows[n]
        scale=pow(rows[n][j],-1,PRIME)
        for k in range(n+1,len(rows)):
            a=rows[k][j]*scale%PRIME
            rows[k]=[(v-a*w)%PRIME for v,w in zip(rows[k],rows[n])]
        n+=1
    return n


def rank2(vectors):
    pivots={}
    for v in vectors:
        while v:
            i=v.bit_length()
            if i not in pivots:
                pivots[i]=v
                break
            v ^= pivots[i]
    return len(pivots)


def mask(idx):
    return sum(EDGEBIT[e] for e in combinations(sorted(idx),2))


def square_forcing(groups):
    rows=[]
    for idx in groups['R3']:
        rows.extend(EDGEBIT[e] for e in combinations(idx,2))
    for idx in groups['R4']:
        rows.extend(mask(t) for t in combinations(idx,3))
        a,b,c,d=idx
        rows.extend(EDGEBIT[e] ^ EDGEBIT[f] for e,f in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))))
    for key,k in [('R5',5),('P6',6)]:
        for idx in groups[key]:
            for t in combinations(idx,3):
                comp=tuple(sorted(set(idx)-set(t)))
                rows.append(mask(t) ^ mask(comp))
    return rank2(rows)


def gradients(n):
    xs=sy.symbols('a:'+str(n))
    def esym(k):
        return sum(sy.prod(c) for c in combinations(xs,k))
    p=(esym(1)-esym(5))**2-4*(1+esym(6))*(1+esym(2)+esym(4)+esym(6))
    return [sy.Poly(p.diff(x),xs).terms() for x in xs]


def rows_and_rank(groups, vals, polys):
    matrix=[]
    for k in range(3,7):
        for idx in groups['P6' if k==6 else f'R{k}']:
            grad=jrows(polys[k],[vals[i] for i in idx])
            matrix.append([grad[idx.index(i)] if i in idx else 0 for i in range(7)])
    return len(matrix), rankmod(matrix)


def atlas(data):
    polys = {k: gradients(k) for k in range(3,7)}
    result = defaultdict(list)
    for row in data:
        if len(row['failures']) != 1:
            continue
        vals=[eval_mod(F(v)) for v in row['entries']]
        k=rows_and_rank(row['structure'],vals,polys)
        result[row['regular_type']].append((row['id'],*k,20-square_forcing(row['structure'])))
    with (DIR/'atlas.tsv').open('w') as out:
        writer=csv.writer(out,delimiter='\t')
        writer.writerow(('type','R3','R4','R5','P6','census_ids','Jacobian ranks mod 1000003','residual independent good-edge classes'))
        for i,(pattern,rows) in enumerate(sorted(result.items()),1):
            ids,counts,ranks,classes=zip(*rows)
            writer.writerow((i,*pattern.split('|'),','.join(map(str,ids)),','.join(map(str,sorted(set(ranks)))),','.join(map(str,sorted(set(classes))))))
    print('type count',len(result),'ranks',sorted({r[2:] for rows in result.values() for r in rows}))


if __name__=='__main__':
    atlas(json.loads((DIR/'census.json').read_text()))
