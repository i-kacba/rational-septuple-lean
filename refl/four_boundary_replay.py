"""Independently verify rational initial places, their tangent matrices and all ordinary guards."""
from four_dyadic_model import *
from math import isqrt
from exceptional_marks import atom

def main():
    empty={}
    for k in target():
        marks=[atom(ALL_MARKS[j]) for j in k]
        fours=set.union(*(m[0] for m in marks));fives=set.union(*(m[1] for m in marks))
        overlaps=[]
        for a in sorted(fours):
            extra=sorted(set().union(*(set(b)-set(a) for b in fives if set(a)<set(b))))
            if len(extra)>=2:overlaps.append([list(a),extra])
        if overlaps:empty[key_string(k)]=overlaps
    assert empty==json.loads(Path('four_empty.json').read_text())
    dyad=json.loads(Path('four_local_cert_2.json').read_text())
    assert set(empty)==set(map(key_string,target()))-dyad.keys()
    rows=json.loads(Path('four_boundary_places.json').read_text())
    assert rows.keys()<=dyad.keys()
    for key,item in rows.items():
        eqs=equations(tuple(map(int,key.split(','))));B=set(item['big']);off=item['big'][0]
        v=list(map(Fraction,item['v']));jet=item['jet'];p=1009;L=item['precision'];m=p**L
        assert v[off]==jet[off]==0
        def normalized(e,y,t):
            coords=[1/t+x if i in B else t*x for i,x in enumerate(y)]
            k,b=e
            f=regular([coords[i] for i in b]) if k=='R' else pieces(coords,b)
            return f*(t*t if k=='R' and len(set(b)&B)==3 else 1)
        # Exact constant coefficient from the ORIGINAL sparse polynomials after the coordinate substitution.
        initial=[];T=sp.symbols('t')
        for e in eqs:
            shift=2 if e[0]=='R' and len(set(e[1])&B)==3 else 0
            key0=(e,tuple(sorted(B)),shift)
            if key0 not in initial_cache:
                a={}
                from math import comb
                from itertools import product
                for ex,coef in terms(e):
                    base=shift+sum(n*(-1 if i in B else 1) for i,n in enumerate(ex))
                    for js in product(*(range(n+1) if i in B else (n,) for i,n in enumerate(ex))):
                        d=base+sum(js[i] for i in B)
                        if d<=0:a[d,js]=a.get((d,js),0)+coef*prod(comb(ex[i],js[i]) for i in B)
                assert all(d==0 or c==0 for (d,j),c in a.items())
                initial_cache[key0]=[(j,c) for (d,j),c in a.items() if not d and c]
            tms=initial_cache[key0]
            assert sum(c*prod(x**n for x,n in zip(v,j)) for j,c in tms)==0
            initial.append([sum(c*j[i]*prod(x**(n-(i==l)) for l,(x,n) in enumerate(zip(v,j))) for j,c in tms if j[i]) for i in range(7) if i!=off])
            residual=Fraction(normalized(e,jet,Fraction(p)))
            assert residual.denominator%p and residual.numerator%m==0
        G=sp.Matrix([[q.numerator*pow(q.denominator,-1,p)%p for q in row] for row in initial]);assert int(G.det())%p
        assert all((u*v0.denominator-v0.numerator)%p==0 for u,v0 in zip(jet,v))
        for i,j in combinations(range(7),2):
            if (i in B)==(j in B):assert (jet[i]-jet[j])%m;continue
            s=v[j if i in B else i]+1
            assert s>0 and isqrt(s.numerator)**2==s.numerator and isqrt(s.denominator)**2==s.denominator
        assert all(jet[i]%m for i in set(range(7))-B)
        for typ,b in eqs:
            if typ=='P':
                ids=sum(b,());given=prod((1+p*jet[i]) if i in B else jet[i] for i in ids)*p**(4-2*len(B&set(ids)))
                assert (given-1)%m
    print(len(empty),'exact overlap obstructions;',len(dyad),'dyadic complements;',len(rows),'ordinary all-place branches replayed')
initial_cache={}
if __name__=='__main__':main()
