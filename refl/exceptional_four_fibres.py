"""All rational seventh roots of ordinary R4/R5 marks on each marked catalogue sextuple."""
from exceptional_marks import *
from superpositions_weak import catalog,square,regular,pieces,esym
from itertools import combinations
from math import prod,isqrt
def radicals(s):
    if s<0 or not square(s):return ()
    r=Q(isqrt(s.numerator),isqrt(s.denominator));return {r,-r}
def candidates(core):
    result=set()
    for n in (3,4):
        for B in combinations(core,n):
            # Extract the quadratic coefficients at 0, +1 and -1.
            c=regular((*B,0));P=regular((*B,1));M=regular((*B,-1));a=(P+M)/2-c;b=(P-M)/2
            if a:result.update((-b+r)/(2*a) for r in radicals(b*b-4*a*c))
            elif b:result.add(-c/b)
            else:assert c!=0,('identically regular block',B)
    return result-set(core)-{0}
def main():
    catalogued={tuple(sorted(v)) for _,v in catalog()};stats=Counter();cases={};hits=[]
    for core in sorted(catalogued):
        idx=range(6);Rg=[i for i in idx if not regular(tuple(v for j,v in enumerate(core) if j!=i))];H=[]
        if len(Rg)>=3:H.append('D')
        for a,b in combinations(Rg,2):
            from superpositions import pairings
            B=[i for i in idx if i not in (a,b)]
            if prod(core[i] for i in B)!=1 and any(not pieces(core,P) for P in pairings(B)):H.append('P');break
        if not H:continue
        S=candidates(core);stats[tuple(sorted(H)),'sextuples']+=1;stats['different seventh candidates per core']+=len(S)
        for z in S:
            failed=[i for i,s in enumerate(core) if not square(1+z*s)]
            if len(failed)>1:continue
            v=(*core,z);t=tuple(sorted(v));t=min(t,tuple(-x for x in t[::-1]))
            if not failed:
                assert all(v) and len(set(v))==7 and all(square(1+x*y) for x,y in combinations(v,2));hits.append(v);continue
            if t not in cases:
                from superpositions_weak import seed_marks
                ms=sorted([m for m in seed_marks(v) if m[0] in ('P','D','4','5')],key=IDS.get);ks=set()
                for row in combinations(ms,4):
                    c=cost(row)
                    if c<=1 and min(cost(s) for s in combinations(row,3))>c:ks.add((canon(row),c))
                cases[t]=dict(values=list(map(str,t)),minimal=sorted(ks))
    print(stats,'near',len(cases),'septuples',hits);Path('exceptional_four_fibres.json').write_text(json.dumps(list(cases.values())))
if __name__=='__main__':main()
