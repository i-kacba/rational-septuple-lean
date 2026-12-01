"""Sieve all quadratic regular-fifth half-angle pencils up to projective height."""
import argparse
from collections import Counter
from functools import cache
from math import gcd
from mw_search import p


@cache
def possible(ell,A,B,C):
    if (B*B-4*A*C)%ell==0 or (A+B+C)*(A-B+C)*((A-C)**2+B*B)%ell==0:
        return 2
    x=p('x'); f=p.Mod(1,ell)*(x**4-1)*(A*x*x+B*x+C)
    ws=p.hyperellcharpoly(f)
    e1=-int(ws.polcoef(3)); e2=int(ws.polcoef(2))
    ap=int(p.ellap(p.ellinit([0,0,0,-4,0]),ell))
    allowed={ap,-ap}
    if any(e1==2*a and e2==2*ell+a*a for a in allowed):
        return 2
    return int(any(e2==2*ell+a*(e1-a) for a in allowed))


def test(ell,abc):
    vals=tuple(i%ell for i in abc)
    lead=next(i for i in vals if i)
    return possible(ell,*(i*pow(lead,-1,ell)%ell for i in vals))


def sweep(H):
    stats=Counter(); rem=[]
    primes=list(map(int,p.primes(2,97)))[1:]
    for A in range(H+1):
        for B in range(-H,H+1):
            if not A and B<=0:
                continue
            for C in range(-H,H+1):
                if gcd(gcd(A,B),C)!=1 or B*B==4*A*C:
                    continue
                stats['pencils']+=1
                if (A+B+C)*(A-B+C)*((A-C)**2+B*B)==0:
                    stats['shared_branch']+=1
                    continue
                abc=(A,B,C)
                multiplicity=2
                for ell in primes:
                    multiplicity=min(multiplicity,test(ell,abc))
                    if multiplicity==0:
                        break
                if multiplicity==2:
                    rem.append(abc)
                else:
                    stats['multiplicity_at_most_'+str(multiplicity)]+=1
    print(dict(stats), 'surviving',len(rem),rem,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--height',type=int,default=20)
    sweep(parser.parse_args().height)
