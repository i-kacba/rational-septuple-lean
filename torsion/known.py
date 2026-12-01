from fractions import Fraction as F
from math import isqrt,prod
from itertools import combinations
from cypari2 import Pari
p=Pari();x=p('x')

def square(y):return y>=0 and isqrt(y.numerator)**2==y.numerator and isqrt(y.denominator)**2==y.denominator

a,q,d,b,e,c=map(F,['4820/6713','-6713/4820','-12404587884/9588301885','3431235/6471332','283285860/1002165649','-9747036/8089165']);xs=(a,q,d,b,e,c)
assert len(set(xs))==6 and 0 not in xs and all(square(u*v+1) for u,v in combinations(xs,2))
if __name__=='__main__':
    import sys
    f=p(1)
    for u in xs:f*=u.numerator*x+u.denominator
    f*=prod(u.denominator for u in xs)
    print('PARI',p('version()'),'height',sys.argv[1],flush=True)
    # direct physical variable, then chart parameter for the anchors
    for chart in ('physical','anchor label'):
        if chart=='physical':curve=f
        else:
            # in this chart both anchor conditions reduce to the one common class gate.
            # Product of four other spokes times the class gate gives degree 10 (genus 4).
            num=a*a-x*x;den=a*(1+x*x);fp=p(1+a*a)*(1+x*x)
            for u in xs[2:]:fp*=den+u*num
            scale=p.denominator(fp,1);curve=fp*scale**2
        pts=p.hyperellratpoints(curve,int(sys.argv[1])); unique=set(F(str(pt[0])) for pt in pts)
        good=[]
        for t in unique:
            z=t if chart=='physical' else (a*a-t*t)/(a*(1+t*t));
            if z and z not in xs and all(square(1+u*z) for u in xs):good.append(z)
        print(chart,'abscissae',sorted(unique),'new',good,flush=True)
