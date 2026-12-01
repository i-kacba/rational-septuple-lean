"""First-order rational divisor classes on the (3,3) model at 5."""
from fractions import Fraction
from itertools import product
from math import prod
from flint import nmod_mat, nmod_poly


CURVE = {(2,3):1,(1,3):-4,(3,2):3,(2,2):4,(1,2):-80,(3,1):84,(2,1):-576,
         (1,1):1024,(0,1):-1024,(3,0):576,(2,0):-6016,(1,0):20480,(0,0):-24576}
# Degrees and coefficients in affine charts. Rows are in increasing x,y order.
SECTIONS = [((1,0), {(0,0):1,(1,0):2}), ((0,1), {(0,0):1,(0,1):4}),
            ((1,1), {(0,0):1,(1,1):3})]
# Each multiplicity triple gives the full special intersection of the three sections.
POINTS = [((-8,-16),(2,0,1)), ((0,-24),(0,2,0)), ((0,None),(0,0,1)),
          ((Fraction(16,3),-8),(1,0,0)), ((4,-4),(0,1,0)),
          ((4,-8),(0,0,1)), ((6,-12),(0,0,3))]


def jets(point, orders):
    length=sum(orders)+1
    # At (0,infinity) the local y coordinate is its reciprocal.
    i,j=(int(q is None) for q in point)
    x,y=(0 if q is None else Fraction(q) for q in point)
    def reduce(q):
        return int(q.numerator)*pow(int(q.denominator),-1,25)%25
    def poly(a):return nmod_poly(a,25)
    def transform(f,d,e):
        return {(d-a if i else a,e-b if j else b):v for (a,b),v in f.items()}
    f=transform(CURVE,3,3)
    assert sum(c*x**a*y**b for (a,b),c in f.items())==0
    x,y=map(reduce,(x,y))
    dx={(a-1,b):a*c for (a,b),c in f.items() if a}
    dy={(a,b-1):b*c for (a,b),c in f.items() if b}
    def value(f,X,Y):return sum(c*X**a*Y**b for (a,b),c in f.items()).truncate(length)
    swap=sum(c*x**a*y**b for (a,b),c in dy.items())%5==0
    X=poly([x,int(not swap)]);Y=poly([y,int(swap)])
    for _ in range(length):
        inverse=value(dx if swap else dy,X,Y).inverse_series_trunc(length)
        correction=(value(f,X,Y)*inverse).truncate(length)
        if not correction:break
        if swap:X-=correction
        else:Y-=correction
    assert not value(f,X,Y)
    sections=[value(transform(h,*shape),X,Y) for shape,h in SECTIONS]
    monomials=[value(transform({(a,b):1},2,2),X,Y) for a,b in product(range(3),repeat=2)]
    defects=[]
    for k,m in enumerate(orders):
        s=sections[k]
        assert all(int(s[t])%5==0 for t in range(m)) and int(s[m])%5
        remainder=poly([int(s[t])//5 for t in range(m)])
        defects.append(remainder*prod(z for n,z in enumerate(sections) if k!=n))
    print(point,'x,y jets',X.coeffs(),Y.coeffs(),'orders',orders)
    return [[int(h[t])%5 for h in monomials+defects] for t in range(length-1)]


def main():
    assert [sum(v[i] for _,v in POINTS) for i in range(3)]==[3,3,6]
    rows=[r for point,orders in POINTS for r in jets(point,orders)]
    A=nmod_mat([r[:9] for r in rows],5);M=nmod_mat(rows,5)
    print('evaluation and augmented ranks',A.rank(),M.rank())
    assert A.rank()==8 and M.rank()==11
    null,dim=A.transpose().nullspace();K=[[int(null[i,j]) for i in range(12)] for j in range(dim)]
    defects=nmod_mat([r[9:] for r in rows],5)
    from itertools import combinations
    for inds in combinations(range(dim),3):
        test=nmod_mat([K[j] for j in inds],5); B=test*defects
        if B.rank()==3:break
    dual=B.inv()*test
    assert dual*A==nmod_mat(3,9,5)
    print('dual rows',dual.tolist())
    print('dual pairings',(dual*defects).tolist())


if __name__=='__main__':main()
