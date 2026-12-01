"""Two rank-zero elliptic controls on the Piezas ordinary chart."""
from fractions import Fraction
from itertools import product
from functools import lru_cache
from cypari2 import Pari
from four_height import R,root
k,r=R.gens()
VERTICAL=str(r-2)
RECIPROCAL=str((r*r-1)*(r-1)**2*k*k-(2*r-1))
def torsion_abscissas(P,model):
    E=P.ellinit(model)
    rank=E.ellrank();assert int(rank[0])==int(rank[1])==0
    size,orders,gens=E.elltors();points=set()
    for c in product(*(range(int(n)) for n in orders)):
        pt=[0]
        for n,g in zip(c,gens):pt=E.elladd(pt,E.ellmul(g,n))
        points.add(tuple(map(str,pt)))
    assert len(points)==int(size)
    xs=sorted({Fraction(t[0]) for t in points if len(t)==2})
    return xs,dict(model=model,rank_bounds=[0,0],points=[list(t) for t in sorted(points)])
@lru_cache(maxsize=1)
def proofs():
    P=Pari()
    # r=2 gives p=q=3. With X=3k the two edge roots t,s give Y=X*t*s.
    xs,first=torsion_abscissas(P,[0,10,0,9,0])
    ks=[x/3 for x in xs if x and root(1+x) and root(1+9/x)]
    assert ks==[1]
    first.update(reason='two edge squares at r=2 force k=1',admissible_before_collision=list(map(str,ks)))
    # k^2 p=q gives X=2r and Y=2k(r-1)(r^2-1) on Y^2=(X-1)(X^2-4).
    xs,second=torsion_abscissas(P,[0,-1,0,-4,4])
    rs=[x/2 for x in xs if x/2 not in (0,-1,1,Fraction(1,2))]
    assert rs==[2]
    second.update(reason='reciprocal fixed locus forces r=2 on the finite chart',after_elementary_r_guards=['2'],r_two=first)
    return {VERTICAL:first,RECIPROCAL:second}
if __name__=='__main__':
    import json
    print(json.dumps(proofs(),indent=1))

