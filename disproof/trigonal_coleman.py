"""Two digits of the genus-four annihilator from rational divisors, at 5 and 7."""
from fractions import Fraction
from itertools import product
from flint import nmod_poly
from sympy import Matrix
from trigonal_rank import CURVE

POINTS = [(-8,-16),(0,-24),(0,None),(Fraction(16,3),-8),(4,-4),(4,-8),(4,None),
          (6,-12),(8,-12),(8,-16),(8,-8),(None,-12),(None,-16),(None,None)]
# Each cut lists its bidegree, coefficients in increasing (k,l) order, and special zeros.
CUTS = {
    3: [(1,1,[0,1,1,0],{0:1,1:2,10:2,13:1})],
    5: [(1,0,[1,2],{0:2,3:1}), (0,1,[1,4],{1:2,4:1}),
        (1,1,[1,0,0,3],{0:1,2:1,5:1,7:3})],
    7: [(1,0,[1,1],{0:1,7:2}), (1,1,[1,5,1,4],{1:3,6:1,10:1,12:1}),
        (2,1,[1,2,5,4,5,6],{0:5,3:1,8:2,12:1})]}

def chart(p, index, length, digits=2, evidence=False):
    n=p**(digits+1)
    x,y=POINTS[index]
    ix,iy=(v is None or Fraction(v).denominator%p==0 for v in (x,y))
    if ix and x is not None:x=1/Fraction(x)
    if iy and y is not None:y=1/Fraction(y)
    def reduce(v):
        q=Fraction(v or 0)
        return q.numerator*pow(q.denominator,-1,n)%n
    x,y=map(reduce,(x,y))
    ring=lambda coeff:nmod_poly(coeff,n)
    def transform(f,d,e):
        return {(d-i if ix else i,e-j if iy else j):v for (i,j),v in f.items()}
    f=transform(CURVE,3,3)
    fx={(i-1,j):i*c for (i,j),c in f.items() if i}
    fy={(i,j-1):j*c for (i,j),c in f.items() if j}
    def ev(f):return sum(c*X**i*Y**j for (i,j),c in f.items()).truncate(length)
    X,Y=ring([x]),ring([y]);swap=int(ev(fy)[0])%p==0
    if swap:Y+=ring([0,1])
    else:X+=ring([0,1])
    for _ in range(length.bit_length()+1):
        der=ev(fx if swap else fy);step=(ev(f)*der.inverse_series_trunc(length)).truncate(length)
        if not step:break
        if swap:X-=step
        else:Y-=step
    assert not ev(f)
    inv=ev(fx if swap else fy).inverse_series_trunc(length)*(-1)**(ix+iy+swap)
    mon=lambda d,e,i,j:ev(transform({(i,j):1},d,e))
    omega=[(inv*mon(1,1,i,j)).truncate(length) for i,j in product(range(2),repeat=2)]
    if evidence: return ix,iy,swap,X,Y,inv,mon
    return mon,omega

def fraction_mod(a,n):
    return a.numerator*pow(a.denominator,-1,n)%n

def weights(p,digits):
    n=p**digits
    # For j >= 2*(digits+1), j-1-v_p(j) >= digits (p odd).
    return {j:a for j in range(1,2*(digits+1)) if (a:=fraction_mod(Fraction(p**(j-1),j),n))}

def integral(omega,z,p,digits):
    n=p**digits
    return [sum(c*z**j*int(w[j-1]) for j,c in weights(p,digits).items())%n for w in omega]

def residue(p,idx,m,d,e,coeff,digits):
    factors=weights(p,digits);last=max(factors)*m
    mon,omega=chart(p,idx,last+m,digits)
    s=sum(c*mon(d,e,i,j) for c,(i,j) in zip(coeff,product(range(d+1),range(e+1))))
    assert int(s[m])%p and all(int(s[k])%p==0 for k in range(m))
    n=p**digits;A=nmod_poly([int(s[k])//p for k in range(m)],n)
    B=nmod_poly([int(s[k+m]) for k in range(last)],n)
    v=(A*B.inverse_series_trunc(last)).truncate(last)
    log=nmod_poly([],n)
    for j,c in factors.items():
        term=(v**j).truncate(m*j)*((-1)**(j+1)*c)
        log+=term.left_shift(last-m*j)
    return [sum(int(log[last-1-k])*int(w[k]) for k in range(last))%n for w in omega]

def logs(p,digits):
    rows=[]
    if p==3:
        for start,end in ((1,7),(0,4)):
            _,omega=chart(p,start,max(weights(p,digits)),digits)
            z=(POINTS[end][0]-POINTS[start][0])//p
            rows.append(integral(omega,z,p,digits))
    for d,e,coeff,orders in CUTS[p]:
        assert sum(orders.values())==3*(d+e)
        rows.append([sum(terms)%p**digits for terms in zip(*(residue(p,idx,m,d,e,coeff,digits) for idx,m in orders.items()))])
    return Matrix(rows)

def annihilator(p,digits):
    n=p**digits;M=logs(p,digits)
    w=Matrix([(-1)**j*M[:,[k for k in range(4) if j!=k]].det() for j in range(4)])
    pivot=next(t for t in w if t%p)
    return M,(w*pow(int(pivot),-1,n)).applyfunc(lambda t:t%n)

if __name__=='__main__':
    for p in (3,5,7):
        M,w=annihilator(p,3);print(p,M.tolist(),list(w))
