"""Exact elimination in the L=2 fibre of the eleven unanchored mirrors."""
import json
from pathlib import Path
from itertools import combinations
from cypari2 import Pari
from mirror_planes import ROOT

def fibre(par, path, value):
    row=json.loads(path.read_text());L,X=map(par,row['projection']);Y,Z=(par(row[k]) for k in ('middle_variable','last_variable'))
    forms=[par(f).subst(L,value) for f in row['remaining']]
    # Work with every pairwise resultant so different eliminated coordinates
    # from unrelated pairs are not accepted as a joint root.
    mid=[f for f in forms if f.poldegree(Z)<=0]
    non=[f for f in forms if f.poldegree(Z)>0]
    mid += [a.polresultant(b,Z) for a,b in combinations(non,2)]
    def strip(f,guards):
        for g in guards:
            while f:
                q,r=par.divrem(f,g,g.variable())
                if r:break
                f=q
        return f
    guards=[X,X-1,X-value,X**2-value,Y,Y-1,Y-value,Y**2-value,X-Y,X*Y-value]
    mid=[strip(f,guards) for f in mid if f]
    elims=[f for f in mid if f.poldegree(Y)<=0]
    non=[f for f in mid if f.poldegree(Y)>0]
    elims += [a.polresultant(b,Y) for a,b in combinations(non,2)]
    candidate=par(0)
    for q in elims:
        if q:candidate=par.gcd(candidate,q)
    if not candidate:return None
    parts=par.factor(candidate)[0];out=[]
    for fac in parts:
        d=int(fac.poldegree(X))
        if d<1:continue
        out.append(d)
    return sorted(out)

def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    for path in sorted((ROOT/'regconf').glob('mirror_[0-9][0-9][0-9]_[0-9][0-9][0-9]_[0-9][0-9][0-9].json')):
        row=json.loads(path.read_text())
        if row['row'][0]==560:continue
        print(row['row'],row['projection'],fibre(p,path,2),flush=True)

if __name__=='__main__':main()
