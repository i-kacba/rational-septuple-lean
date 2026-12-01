from quotient import *
from functools import lru_cache
from math import lcm
from itertools import chain
from pathlib import Path

def vp(x,p):
 if not x:return 10**5
 n=0
 while x%p==0:x//=p;n+=1
 return n

@lru_cache(None)
def square_res(mod):return {i*i%mod for i in range(mod)}

def no_points(ds,K,prime,N):
 poly=[ds[0]*ds[1]*ds[2],-K*sum(x*y for x,y in combinations(ds,2)),K*K*sum(ds),-K**3]
 e=min(vp(c.numerator,prime)-vp(c.denominator,prime) for c in poly if c);w=F(prime)**(-2*(e//2));mod=prime**N;c=[(w*x).numerator*pow((w*x).denominator,-1,mod)%mod for x in poly];sq=square_res(mod)
 def ok(v,c):
  s=v*v%mod;return (((c[3]*s+c[2])*s+c[1])*s+c[0])%mod in sq
 return not any(ok(v,c) for v in range(mod)) and not any(ok(v,c[::-1]) for v in range(0,mod,prime))

if __name__=='__main__':
 for s in Path(__file__).with_name('quotient_search.log').read_text().splitlines():
  k=F(s.split()[0]);abc,K,rr,d,H,E2,E3=setup(k)
  bad=[ell for ell,n in [(2,8),(3,5),(5,3),(7,3),(11,2),(13,2),(17,2),(19,2),(23,2),(29,2),(31,2)] if no_points(d,K,ell,n)]
  print(k,abc[0],bad)
