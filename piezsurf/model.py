"""Exact model of S: Piezas sextuple (pairing ad|bc) + common fifth x of (a,b,c,e),(b,d,e,f)."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

def is_sq(q):
    q=F(q)
    return q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
def rt(q):
    q=F(q); return F(isqrt(q.numerator),isqrt(q.denominator))
def esym(xs,k): return sum(prod(c) for c in combinations(xs,k))
def R4(*v): return esym(v,1)**2-4*(1+esym(v,2)+esym(v,4))
def R5(*v): return (esym(v,1)-esym(v,5))**2-4*(1+esym(v,2)+esym(v,4))
def fifth_sum(q):
    m=prod(q); return 2*(esym(q,1)*(m+1)+2*esym(q,3))/(m-1)**2
def fifths(q, root=None):
    m=prod(q); N=esym(q,1)*(m+1)+2*esym(q,3)
    if root is None: root=prod(rt(x*y+1) for x,y in combinations(q,2))
    return (N+2*root)/(m-1)**2,(N-2*root)/(m-1)**2
def check(xs):
    return [(i,j) for i,j in combinations(range(len(xs)),2) if not is_sq(xs[i]*xs[j]+1)]
def is_septuple(xs):
    return len(set(xs))==7 and 0 not in xs and not check(xs)

def from_rUV(r,U,V,asign=1):
    """Piezas quadruple with ad=p=r^2-1, bc=q=(2r-1)/(r-1)^2, ac=U, ab=V.  Needs U*V/q square."""
    r,U,V=F(r),F(U),F(V)
    p=r*r-1; q=(2*r-1)/(r-1)**2
    a=asign*rt(U*V/q); b=V/a; c=U/a; d=p/a
    return a,b,c,d
def septuple_from_abcd(a,b,c,d):
    """returns list of (e,f,x,x2) for both labelings: x = other fifth of abce, x2 = fifths of bdef"""
    out=[]
    e1,f1=fifths([a,b,c,d])
    for e,f in ((e1,f1),(f1,e1)):
        x=fifth_sum([a,b,c,e])-d
        out.append((e,f,x,R5(b,d,e,f,x)))
    return out

if __name__=='__main__':
    a,b,c,d,e,f=F(363,680),F(136,165),F(600,187),F(1054,165),F(-319,2040),F(8325,1496)
    r=F(21,10); U=a*c; V=a*b
    print('U,V=',U,V,'p',a*d,'q',b*c)
    A=from_rUV(r,U,V)
    print('recovered',A, A==(a,b,c,d))
    for E,Fv,x,res in septuple_from_abcd(*A):
        print('e,f,x,R5=',E,Fv,x,res)
