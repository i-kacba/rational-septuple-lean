from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import prod
import json
import sys

from piezas_last import P, s, t, x, branch_check, g, pairs_root, regular5_entries, four_entry, specialized
from scout_formulas import sqrtq, is_sq

DIR = Path(__file__).resolve().parent


def marking(entry,label):
    j=next((j for j in range(92) if j+1==label),None)
    row=entry[j]
    assert row['id']==label and len(row['structure']['piezas'])==1
    pairs=row['structure']['piezas'][0]
    return [F(row['entries'][i]) for i in pairs]


def model(core, pencil='ratio', transform=None, prime=None):
    a,b,c,d=core
    p,q=a*b,c*d
    M=p*q
    if transform is not None:
        assert pencil=='ratio'
        E=P.ellinit([0,str(1+M),0,str(M),0])
        V=q*a/c
        G=P.ellrank(E)[3][0]
        Pt=P([str(V),str(V*sqrtq(1+V)*sqrtq(1+M/V))])
        V=F(str(P.elladd(E,Pt,P.ellmul(E,G,2*transform))[0]))
        U=a*c
        assert is_sq(U*V/q) and is_sq(1+V) and is_sq(1+M/V)
        a=sqrtq(U*V/q); c=U/a; b,d=p/a,q/c
    coerce=(lambda z:P.Mod(g(z),prime)) if prime else g
    xx=coerce(1)*x
    r=sqrtq(1+p); r2=sqrtq(1+q)
    rs={(0,1):coerce(r),(2,3):coerce(r2)}
    if pencil=='ratio':
        v=a/c
        vals=[xx,coerce(p)/xx,xx/coerce(v),coerce(q*v)/xx]
        ss,tt=coerce(1)+xx*xx/coerce(v),xx*xx+coerce(M*v)
        rs.update({(0,3):coerce(sqrtq(1+q*v)),(1,2):coerce(sqrtq(1+p/v))})
        i,j=(0,2),(1,3)
    else:
        u=a*c
        vals=[xx,coerce(p)/xx,coerce(u)/xx,coerce(q/u)*xx]
        ss,tt=coerce(1)+coerce(q/u)*xx*xx,xx*xx+coerce(p*u)
        rs.update({(0,2):coerce(sqrtq(1+u)),(1,3):coerce(sqrtq(1+M/u))})
        i,j=(0,3),(1,2)
    if prime:
        assert all(f.poldegree(x)==2 and P.gcd(f,f.deriv(x)).poldegree(x)==0 for f in (ss,tt))
        assert P.gcd(ss,tt).poldegree(x)==0
    S=s*s-ss
    T=P.Mod(1,S)*(t*t-tt)
    def embed(f):
        return P.Mod(P.Mod(f,S),T)
    vals=list(map(embed,vals))
    rs={ij:embed(e) for ij,e in rs.items()}
    rs[i]=embed(s)
    rs[j]=P.Mod(t,T)/embed(xx)
    for sign in (1,-1):
        z=regular5_entries(vals,rs,tuple(range(4)),sign)
        for k,h in pairs_root(rs,tuple(range(4)),sign,vals).items():
            rs[(k,len(vals))]=h
        vals.append(z)
    rs[4,5]=(vals[0]+vals[1]-vals[2]-vals[3])/coerce(M-1)
    assert all(rs[i,j]**2==1+vals[i]*vals[j] for i,j in rs)
    return (p,q,ss,tt,vals,rs)


def regular_candidates(vals,rs):
    targets=[]
    for m in (3,4):
        for I in combinations(range(6),m):
            for sign in (1,-1):
                if m==4 and prod(vals[i] for i in I)==1:
                    yield (m,I,sign),None
                    continue
                z=(four_entry if m==3 else regular5_entries)(vals,rs,I,sign)
                yield (m,I,sign),z


def audit(case,core,pencil='ratio',shift=None):
    p,q,ss,tt,v,rs=model(core,pencil,shift)
    skipped=[]
    survivors=[]
    stats={}
    for key,z in regular_candidates(v,rs):
        if z is None or z==0 or z in v:
            skipped.append((key,'pole' if z is None else 'zero' if z==0 else v.index(z)))
            continue
        others=[i for i in range(6) if i not in key[1]]
        values=[branch_check(1+z*v[i],ss,tt) if 1+z*v[i] else ('zero',0,True) for i in others]
        count=sum(a[1]>0 for a in values)
        stats[count]=stats.get(count,0)+1
        if count<2:
            survivors.append((key,values))
    print(case,pencil,'shift',shift,'summary',stats,'duplicates',skipped,'unresolved',survivors,flush=True)


if __name__=='__main__':
    entries=json.loads((DIR/'census.json').read_text())
    labels=tuple(map(int,sys.argv[1:])) or (23,43,60,67,76)
    for label in labels:
        core=marking(entries,label)
        for pen in ('ratio','product'):
            audit(label,core,pen)
        audit(label,core,'ratio',1)
