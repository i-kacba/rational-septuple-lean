"""Use the guarded (16,28) plane to resieve the difficult 560,586,612 axes."""

import argparse
from fractions import Fraction

from sympy import primerange
from mirror_models import HERE,Models,target_rows
from mirror_plane_search import shape,guarded_projection,decode_pairs


def allowed(m,P,q):
    p,x,y = m.pari,m.x,m.y
    squares = {i*i%q for i in range(q)}
    F = P*p.Mod(1,q)
    levels = set()
    for X in squares:
        f = F.subst(x,X)
        if not f:
            ys = range(q)
        elif f.poldegree(y)>0:
            ys = [int(a.lift()) for a in p.polrootsmod(f,q)]
        else:
            continue
        for Y in ys:
            L = X*(1+2*Y-Y*Y-X)%q
            if L in squares and (1-L)%q in squares:
                levels.add(L)
    tests = {t for t in range(q) if pow(1+t*t,-1,q) in levels}
    if 0 in levels:
        tests.add(q)
    return tests


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--maxprime", type=int, default=997)
    args = ap.parse_args()
    m = Models()
    p,x,y = m.pari,m.x,m.y
    row = (560,586,612)
    index = target_rows().index(row)
    P,L,forms = shape(m,row)
    principal,exceptional = guarded_projection(m,P,L,forms,row)
    assert exceptional<=set(map(Fraction,("-1/2","0","1")))
    # 0 and 1 are guarded, and L<0 at Y=-1/2 with X>0.
    P = principal/principal.content()
    candidates = []
    with (HERE/"mirror_axis_997_survivors.txt").open() as source:
        for line in source:
            a,b,mask = map(int,line.split())
            if mask>>index&1:
                candidates.append((a,b))
    for q in reversed(list(primerange(3,args.maxprime+1))):
        if q%4==1:
            continue
        residues = allowed(m,P,q)
        candidates = [(a,b) for a,b in candidates
                      if (a*pow(b,-1,q)%q if b%q else q) in residues]
        print("prime",q,"allowed",len(residues),"survivors",len(candidates),flush=True)
        if not candidates:
            break
    unresolved = hits = 0
    for a,b in candidates:
        t = Fraction(a,b)
        L0 = 1/(1+t*t)
        axis = L-p(str(L0))
        ypol = p.polresultant(P,axis,x)
        if not ypol:
            unresolved += 1
            print("unresolved axis",t,flush=True)
            continue
        pairs = ((X,Y) for Y in m.roots(ypol,y)
                 for X in m.roots(axis.subst(y,p(str(Y))),x))
        complete,values = decode_pairs(m,L,forms,row,pairs)
        unresolved += int(not complete)
        for values,witnesses in values:
            hits += 1
            print("SEPTUPLE",values,witnesses,flush=True)
    print("complete","exact fibres",len(candidates),"unresolved",unresolved,"septuples",hits)


if __name__=="__main__":
    main()
