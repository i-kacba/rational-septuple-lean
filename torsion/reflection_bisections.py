"""Find low-genus quadratic extensions for polynomial abscissae of the integral model."""
from itertools import product
from cypari2 import Pari
from sys import argv
p=Pari(); m=p('m'); A=(1+m*m)**2; B=4*m*(1-m*m)
N=int(argv[1]) if len(argv)>1 else 3
counts={}; classes={}
for coeff in product(range(-N,N+1),repeat=5):
    X=p.Polrev(coeff,m); q=(X-A)*(X-B)*(X+B)
    if not q: continue
    fac=p.factor(q); d=p(1); deg=0
    for k,e in zip(fac[0],fac[1]):
        if int(e)%2:
            deg+=int(p.poldegree(k)); d*=k
    if deg>4 or deg==0: continue
    # factor() over Q removes numerical content; polynomials are normalized.
    scale=p.pollead(q)
    for k,e in zip(fac[0],fac[1]): scale/=p.pollead(k)**int(e)
    d*=p.core(scale*p.denominator(scale)**2)
    key=str(d); count=counts.get(deg,0);counts[deg]=count+1
    if key not in classes:
        classes[key]=str(X);print(deg,'|',d,'|',X,flush=True)
print('counts',counts,'classes',len(classes))
