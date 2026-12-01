"""Quadratic bisections cut out by integral-model chords through a known section."""
from cypari2 import Pari
from itertools import product
from math import gcd
from sys import argv
p=Pari();m=p('m');A=(m*m+1)**2;B=4*m*(1-m*m);Y0=B*(1+m*m)
N=int(argv[1]);D=int(argv[2]);seen=set();results={}
for den in range(1,D+1):
    for i,j,k in product(range(-N,N+1),repeat=3):
        if gcd(gcd(gcd(i,j),k),den)>1:continue
        M=i+j*m+k*m*m;disc=(den*den*A+M*M)**2+4*den**4*B*B+8*den**3*Y0*M
        if not disc:continue
        ff=p.factor(disc); degree=sum(int(p.poldegree(h)) for h,e in zip(ff[0],ff[1]) if int(e)%2)
        if degree>2 or not degree:continue
        v=p(1);lc=p.pollead(disc)
        for h,e in zip(ff[0],ff[1]):
            if int(e)%2:v*=h
            lc/=p.pollead(h)**int(e)
        v*=p.core(lc*p.denominator(lc)**2);key=str(v)
        if key not in seen:print('quadratic',v,'slope',M/den,flush=True);seen.add(key)
print('number',len(seen))
