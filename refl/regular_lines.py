"""Restrict the six signed regular-extension square classes to projective lines."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd


def norm(v):
    h=gcd(gcd(v[0],v[1]),v[2])
    if next(t for t in v if t)<0: h=-h
    return tuple(i//h for i in v)


def cross(u,v):
    w=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
    return norm(w) if any(w) else None


forms={(1,0,0):1,(0,1,0):2,(1,1,0):3,(1,0,-1):4,(1,0,1):4|16,
       (0,1,-1):8,(0,1,1):8|16,(1,1,-1):32,(1,1,1):32}


def meets_ordinary(line):
    a,b,c=line
    # Extremes on the strict open triangle x>0, y>0, x+y<1.
    return min(c,a+c,b+c)<0<max(c,a+c,b+c) and line!=(1,-1,0)


def restriction(line):
    branches=defaultdict(int)
    for L,mask in forms.items():
        branches[cross(L,line)]^=mask
    vecs=[m for m in branches.values() if m]
    basis={}
    for m in vecs:
        while m:
            j=m.bit_length()
            if j not in basis:
                basis[j]=m
                break
            m^=basis[j]
    rank=len(basis); genus=1+2**(rank-2)*(len(vecs)-4)
    return len(vecs),rank,int(genus)


if __name__=='__main__':
    vertices={cross(a,b) for a,b in combinations(forms,2)}
    candidates={cross(a,b) for a,b in combinations(vertices,2)}-set(forms)
    lines=[l for l in candidates if meets_ordinary(l)]
    results=Counter(restriction(l) for l in lines)
    print('vertices',len(vertices),'secants',len(candidates),'ordinary secants',len(lines),'distribution',dict(sorted(results.items())))
    print('lowest',sorted((restriction(l),l) for l in lines)[:14])
