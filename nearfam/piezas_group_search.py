from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod
import json

from piezas_group_audit import all_candidates, relevant_combination
from piezas_surface_search import DIR, canonical, ellipse_points
from piezas_regular_audit import marking, P
from scout_formulas import regular_fifths, sqrtq, is_sq, check


def group_candidates(xs):
    w={ij:sqrtq(1+xs[ij[0]]*xs[ij[1]]) for ij in combinations(range(6),2)}
    keys=all_candidates()
    for I in combinations(range(6),3):
        a,b,c=(xs[j] for j in I); h=a*b*c
        u,v,z=a*b,a*c,b*c
        E=P.ellinit([0,str(u+v+z),0,str(u*v+u*z+v*z),str(u*v*z)])
        O=P([0]); P0=P([0,str(h)]); S=P([1,str(prod(w[ij] for ij in combinations(I,2)))])
        D={i:P([str(h*xs[i]),str(h*prod(w[tuple(sorted((i,j)))] for j in I))]) for i in range(6) if i not in I}
        def add(X,Y):
            return P.elladd(E,X,Y)
        def mul(X,n):
            return P.ellmul(E,X,n)
        for key,result in relevant_combination(keys,I,S,P0,D,add,mul):
            if result!=O:
                yield key,F(str(result[0]))/h


if __name__=='__main__':
    db=json.loads((DIR/'census.json').read_text())
    given={canonical(tuple(map(F,item['entries']))) for item in db}
    all_seen=set()
    for label in (23,43,60,67,76):
        a,b,c,d=marking(db,label); p=a*b; q=c*d; M=p*q
        U,V=a*c,q*a/c
        params={(u,V) for u in ellipse_points(M,U,1,90)}|{(U,v) for v in ellipse_points(M,V,1,90)}
        checked=set(); results=Counter()
        for uc,vc in sorted(params):
            if not is_sq(uc*vc/q):
                continue
            ac=sqrtq(uc*vc/q); cc=uc/ac; bc=p/ac; dc=q/cc
            xyz=(ac,bc,cc,dc,*regular_fifths(ac,bc,cc,dc))
            if any(not z for z in xyz) or len(set(xyz))!=6:
                continue
            assert not check(xyz)
            if canonical(xyz) in checked:
                continue
            checked.add(canonical(xyz))
            for key,z in group_candidates(xyz):
                if not z or z in xyz:
                    continue
                results['candidates']+=1
                new=tuple(xyz)+(z,)
                edges=check(new)
                if len(edges)>1 or canonical(new) in all_seen:
                    continue
                ident=canonical(new); all_seen.add(ident)
                results['found']+=1
                print('return',label,key,'known',ident in given,'failures',edges,*new,flush=True)
        print('case',label,'surfaces sampled',len(checked),'trials',results,flush=True)
