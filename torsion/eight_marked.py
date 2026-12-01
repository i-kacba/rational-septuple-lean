from eight import *

def rt(x):return F(isqrt(x.numerator),isqrt(x.denominator))

def check(t,limit):
    E=p.ellinit([0,1-t*t,0,-t*t,0]);gen=p.ellrank(E,0)[3];
    if len(gen)==0:return 0,[]
    T=[p(t*t),0];dec={}
    for coeffs in product(range(-limit,limit+1),repeat=len(gen)):
        if not any(coeffs) or next(n for n in coeffs if n)<0:continue
        Q=[0]
        for n,G in zip(coeffs,gen):Q=p.elladd(E,Q,p.ellmul(E,G,2*n))
        for R in [Q,p.elladd(E,Q,T)]:
            if len(R)<2:continue
            x=F(str(R[0])); ell=rt(x-t*t);r=rt(x);assert r*r==x and ell*ell==x-t*t
            dec[ell]=r
    vals=[]
    for ell,em in combinations(dec,2):
        v=ell/em
        if square(v) and square(1+v):
            r=dec[ell];s=dec[em];vals.append((r*s/t,r*t/s,s*t/r,rt(v)))
    return len(dec),vals

if __name__=='__main__':
 import sys
 seen=set()
 for n in range(2,int(sys.argv[1])+1):
  for m in range(1,n):
   if gcd(m,n)!=1 or (n+m)%2==0:continue
   t=F(2*m*n,n*n-m*m)
   for t1 in [t,1/t]:
    if t1 in seen:continue
    seen.add(t1)
    try:
      count,vs=check(t1,3)
      if count:print(t1,count,vs,flush=True)
    except Exception as exc:print(t1,'failure',exc,flush=True)
