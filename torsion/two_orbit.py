from quotient import *
import sys
x=p('x')

def two(k):
 z=setup(k)
 if z is None:return
 (a,b,c),K,*_=z
 m0=a-1/(2*a); ys=-1/(4*a);beta=1-K;alpha=2*beta*m0-2*ys
 plus=-(4*a*a+4*a*x+1)*(-4*a**4-4*a**3*x-5*a*a+4*x*x-2)/(4*a*a)
 def minus(t):return (2*a*t-1)*(2*a*a+2*a*t+1)*(2*a*t+2*t*t-1)/(2*a*a)
 vv=[F(str(p.polcoef(plus,j))) for j in range(4)]; d0,d1,d2,d3=vv
 E=p.ellinit([0,d2,0,d3*d1,d3*d3*d0]);tor=p.elltors(E);r=p.ellrank(E);roots=set(); gens=r[3];
 for ii in range(int(tor[1][0])):
  for jj in range(int(tor[1][1]) if len(tor[1])>1 else 1):
   Q0=p.ellmul(E,tor[2][0],ii)
   if len(tor[1])>1: Q0=p.elladd(E,Q0,p.ellmul(E,tor[2][1],jj))
   import itertools
   for ks in itertools.product(range(-2,3),repeat=len(gens)):
    if any(ks) and next(n for n in ks if n)<0:continue
    Q=Q0
    for n,G in zip(ks,gens):Q=p.elladd(E,Q,p.ellmul(E,G,n))
    if len(Q)<2:continue
    t=F(str(Q[0]))/d3
    if (x0:=minus(t))<0 or not rational_square(x0):continue
    L=t*t-beta;N=alpha-2*K*t
    if not L or not N: continue
    m=m0+N/L;sha=F(str(Q[1]))/(d3*L); dh=F(isqrt(x0.numerator),isqrt(x0.denominator))/L
    h=a*b*c; n1=a*(1-((sha+dh)/2)**2);n2=a*(1-((sha-dh)/2)**2)
    vals=tuple(sorted((a,-1/a,b,c,n1,n2)))
    if len(set(vals))==6 and 0 not in vals and all(rational_square(1+u*v) for u,v in combinations(vals,2)):roots.add(vals)
 return r[:2],tor[1],roots

if __name__=='__main__':
 seen=set()
 for n in range(2,int(sys.argv[1])+1):
  for m in range(1,n+1):
   k=F(n,m)
   if gcd(m,n)>1:continue
   a=(k-2/k)/2
   if abs(a) in seen:continue
   seen.add(abs(a));res=two(k)
   if res:print(k,'a',a,'rank/tors',res[0],res[1],res[2],flush=True)
