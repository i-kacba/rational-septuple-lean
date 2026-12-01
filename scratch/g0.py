# For triples {a,b,c}, solve G(a,b,c,d)=0 for d; test whether d extends the triple.
import itertools, random
from gmpy2 import mpq, is_square, isqrt
def issq(q): return q>=0 and is_square(q.numerator) and is_square(q.denominator)
def sqrtq(q): return mpq(isqrt(q.numerator), isqrt(q.denominator))
random.seed(5)
def triples(N):
    # a, b=(r^2-1)/a, c = regular extension or random third via parameter
    out=[]
    for _ in range(N):
        a=mpq(random.randint(-20,20) or 1, random.randint(1,20))
        r=mpq(random.randint(-30,30), random.randint(1,30))
        b=(r*r-1)/a
        if b==0 or b==a: continue
        # third element: c such that ac+1, bc+1 squares: param via known point c=0: ac+1=(1+k*?)... use c=a+b+2r and random point on conic
        # general: c with ac+1=s^2, bc+1=t^2 -> b s^2 - a t^2 = b - a, point (1,1); line s=1+u, t=1+m u
        m=mpq(random.randint(-30,30), random.randint(1,30))
        den=b-a*m*m
        if den==0: continue
        u=(2*a*m-2*b)/den
        s=1+u; c=(s*s-1)/a
        if c==0 or c in (a,b): continue
        out.append((a,b,c))
    return out
cnt=0; hits=0; partial={}
for a,b,c in triples(200000):
    p=a*b*c
    A2=p*p+1; B1=-(a+b+c+3*p); C0=a*a+b*b+c*c-2*a*b-2*a*c-2*b*c-3
    disc=B1*B1-A2*C0
    if not issq(disc): continue
    cnt+=1
    sd=sqrtq(disc)
    for d in [(-B1+sd)/A2,(-B1-sd)/A2]:
        if d==0: continue
        k=sum(issq(x*d+1) for x in (a,b,c))
        partial[k]=partial.get(k,0)+1
        if k==3:
            hits+=1
            if hits<=10: print("degenerate sextuple seed", a,b,c,d)
print("disc squares",cnt,"partial",partial)
