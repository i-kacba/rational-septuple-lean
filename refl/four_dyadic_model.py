"""Polynomial systems for lifting the 352 four-mark curves in valuation coordinates."""
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
from fractions import Fraction
import json
import sympy as sp
from exceptional_four_real import equations,regular,pieces,ALL_MARKS
from superpositions import permutations_to_seed
X=sp.symbols('x:7'); QMOD=2**64
def target():
    return [tuple(r['key']) for fn in ('exceptional_four_local.json','exceptional_multi_local.json') for r in json.loads(Path(fn).read_text()) if r['C']==0]
def key_string(k):return ','.join(map(str,k))
@lru_cache(None)
def terms(eq):
    kind,*items=eq
    if kind=='P':f=pieces(X,items[0])
    elif kind=='R':f=regular([X[i] for i in items[0]])
    else:
        a,b,d=items; vs=[X[i] if i!=7 else 0 for i in a];p=prod(vs);e3=sum(prod(h) for h in combinations(vs,3));n=(1+p)*sum(vs)+2*e3
        f=(1-p)**2*((X[b] if b!=7 else 0)+(X[d] if d!=7 else 0))-2*n
    return tuple((m,int(c)) for m,c in sp.Poly(f,*X).terms())
def systems(row):
    orig=equations(row);blocks=[tuple(sorted((*b,7))) if len(b)==4 else b for k,b in orig if k=='R'];seen=set();tree=[];edges=[]
    for i,b in enumerate(blocks):
        if i in seen:continue
        tree.append(('R',tuple(j for j in b if j!=7)));seen.add(i);todo=[i]
        while todo:
            j=todo.pop(0);c=set(blocks[j])
            for k,bb in enumerate(blocks):
                a=c.intersection(bb)
                if len(a)!=4 or k in seen:continue
                s,t=sorted(c.symmetric_difference(bb));e=('V',tuple(sorted(a)),s,t);tree.append(e);seen.add(k);todo.append(k)
    tree.extend(e for e in orig if e[0]=='P');assert len(tree)==len(orig)==6
    return orig,tree
def vp2(n):return (n&-n).bit_length()-1
def unit_parts(s):
    a=Fraction(s);h=vp2(a.numerator)-vp2(a.denominator);n=a/Fraction(2)**h
    return h,(n.numerator*pow(n.denominator,-1,QMOD))%QMOD
def main():
    ids={};rows=[]
    def index(e):
        if e not in ids:ids[e]=len(ids)
        return ids[e]
    for k in target():
        orig,tree=systems(k);rows.append([ALL_MARKS[k[0]][0],*map(index,orig),*map(index,tree)])
    with open('four_dyadic_model.dat','w') as f:
        print(len(ids),len(rows),file=f)
        for e in ids:
            tt=terms(e);print(len(tt),*(z for m,c in tt for z in (c,*m)),file=f)
        for row in rows:print(*row,file=f)
        for i in (0,315):
            perms=permutations_to_seed(ALL_MARKS[i]);print(len(perms),file=f)
            for p in perms:print(*p,file=f)
    with open('four_dyadic_centres.dat','w') as f:
        for head,core,zs in json.loads(Path('four_dyadic_seeds.json').read_text()):
            base=list(map(unit_parts,core))
            for z in zs:
                coords=[unit_parts(z),*base];print(head,*(n for c in coords for n in c),file=f)
    print(len(ids),'polynomials;',len(rows),'rows')
if __name__=='__main__':main()
