"""Evaluate the exact two-edge criterion at rational parameters of bounded height."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import gcd
from cypari2 import Pari

def classify(par,m):
    # m=1 is a nodal cubic. The bonds 9/16 and 16/9 give the two rational square roots.
    if m==1:
        return 'occurs'
    v=par(str(m)); E=par.ellinit([0,4-2*v,0,v*v,0])
    lo,hi,*_=E.ellrank(); tors=E.elltors()[0]
    if int(lo)>0 or int(tors)>4:
        return 'occurs'
    if int(hi)==0 and int(tors)==4:
        return 'forbidden'
    return 'unresolved'

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__);ap.add_argument('--height',type=int,default=25)
    args=ap.parse_args(); H=args.height
    par=Pari();par.default('nbthreads',1)
    outcomes=Counter(); integers=[]
    for d in range(1,H+1):
        for n in range(-H,H+1):
            if not n or gcd(n,d)!=1:continue
            m=Fraction(n,d); verdict=classify(par,m); outcomes[verdict]+=1
            if d==1 and verdict=='forbidden':integers.append(n)
            if verdict=='unresolved': print('unresolved',m)
    print('height',H,'counts',dict(outcomes),'forbidden integers',integers)
