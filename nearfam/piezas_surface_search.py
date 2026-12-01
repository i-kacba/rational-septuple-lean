from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from collections import defaultdict
import json
import sys

from piezas_regular_audit import DIR, marking, P
from scout_formulas import check, is_sq, sqrtq, regular_fourths, regular_fifths


def ellipse_points(M,w0,terms=4,max_bits=128):
    E=P.ellinit([0,str(1+M),0,str(M),0]); gens=P.ellrank(E)[3]
    marked=P([str(w0),str(w0*sqrtq(1+w0)*sqrtq(1+M/w0))])
    steps=[[P.ellmul(E,g,2*k) for k in range(-terms,terms+1)] for g in gens]
    points={w0}
    for coeffs in product(range(-terms,terms+1),repeat=len(steps)):
        if sum(map(abs,coeffs))>terms:
            continue
        Q=marked
        for i,k in enumerate(coeffs):
            if k:
                Q=P.elladd(E,Q,steps[i][terms+k])
        if len(Q)<2 or not Q[0]:
            continue
        w=F(str(Q[0]))
        if max(abs(w.numerator).bit_length(),w.denominator.bit_length())>max_bits:
            continue
        assert is_sq(1+w) and is_sq(1+M/w)
        points.add(w)
    return points


def canonical(xs):
    a,b=tuple(sorted(xs)),tuple(sorted(-x for x in xs))
    return min(a,b)


def possible_extensions(vals):
    for I in combinations(vals,3):
        yield from regular_fourths(*I)
    for I in combinations(vals,4):
        D=prod(I)
        if D!=1:
            yield from regular_fifths(*I)
        else:
            a,b,c,d=I
            den=4*d*(1+a*b)*(1+a*c)*(1+b*c)
            if den:
                yield ((a+b-c-d)**2-4*(1+a*b)*(1+c*d))/den


def verify_extra(entry,src,cases):
    xs=[*entry,src]
    if not all(xs) or len(set(xs))!=7:
        return
    misses=sum(not is_sq(1+x*src) for x in entry)
    if misses>1:
        return
    assert len(check(xs))==misses
    if canonical(xs) in cases:
        return
    cases.add(canonical(xs))
    print('FOUND',21-misses,'edges',','.join(map(str,xs)),'misses',check(xs),flush=True)


def main(n,terms):
    rows=json.loads((DIR/'census.json').read_text())
    a,b,c,d=marking(rows,n); p,q=a*b,c*d; M=p*q
    us=ellipse_points(M,a*c,terms); vs=ellipse_points(M,q*a/c,terms)
    print('case',n,'p,q',p,q,'ratio grid',len(us),len(vs),flush=True)
    by_u=defaultdict(list); by_v=defaultdict(list); out=set(); named=set()
    base=canonical((a,b,c,d,*regular_fifths(a,b,c,d)))
    always=set(base)
    for U,V in product(us,vs):
        if not is_sq(U*V/q):
            continue
        aa=sqrtq(U*V/q); cc=U/aa; bb,dd=p/aa,q/cc
        vals=canonical((aa,bb,cc,dd,*regular_fifths(aa,bb,cc,dd)))
        if all(vals) and len(set(vals))==6:
            assert not check(vals)
            by_u[U].append(vals);by_v[V].append(vals)
            if vals not in out:
                out.add(vals)
    print('sextuples',len(out),flush=True)
    count=0
    for vals in sorted(out):
        for z in set(possible_extensions(vals))-set(vals)-{0}:
            verify_extra(vals,z,named)
            count+=1
    print('regular trials',count,flush=True)
    pool={x for s in out for x in s}|{-x for s in out for x in s}
    for z in pool-always:
        verify_extra(base,z,named)
    for side in [by_u,by_v]:
        for line in side.values():
            vals_at_line=set(line)
            pool={x for s in vals_at_line for x in s}|{-x for s in vals_at_line for x in s}
            for vals in vals_at_line:
                for z in pool-set(vals):
                    verify_extra(vals,z,named)
    faces=defaultdict(list)
    overlaps=set()
    for vals in out:
        for es in (vals,tuple(sorted(-x for x in vals))):
            for I in combinations(es,4):
                for other in faces[I]:
                    if other!=es:
                        overlaps.add(canonical(set(other)|set(es)))
                faces[I].append(es)
    for pair in overlaps:
        for xs in combinations(pair,7):
            if len(check(xs))<=1:
                print('OVERLAP',len(pair),','.join(map(str,xs)),check(xs),flush=True)
    print('searched grids',len(by_u),len(by_v),'signed four-entry overlap unions',len(overlaps),'total near or complete',len(named),flush=True)


if __name__=='__main__':
    main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 3)
