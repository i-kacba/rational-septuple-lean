"""Generate H-first or fixed-anchor candidates from a split cubic with a marked point."""
from collections import Counter
from itertools import combinations
from math import gcd
import json, sys
from mw_search import Q, p, sq, sqrtq, small
from twisted_extensions import cubic
from twisted_neighbours import finite_combinations
from regular_hunt import signed_output

def candidates(E, base, marks, depth):
    rank=p.ellrank(E,0,p([base,*marks]))
    basis=[p.ellmul(E,P,2) for P in rank[3]]
    if not basis: basis=[p.ellsub(E,P,base) for P in marks]+[p.ellmul(E,base,2)]
    tors=p.elltors(E); shifts={str(base):base}
    for T,n in zip(tors[2],tors[1]):
        shifts={str(V):V for W in shifts.values() for j in range(int(n))
                for V in [p.elladd(E,W,p.ellmul(E,T,2*j))]}
    for P in finite_combinations(E,basis,depth):
        for T in shifts.values():
            for R in (p.elladd(E,T,P),p.ellsub(E,T,P)):
                if len(R)==2: yield Q(str(R[0]))

def h_first(c,k,depth,bits,stats):
    # y=d-k, e^2=1-y^2, h^2=1-cd. U=c*y and V=c*e*h.
    A,B,C= -c,c,1-c*k
    E=p.ellinit([0,-p(str(A+B+C)),0,p(str(A*B+A*C+B*C)),-p(str(A*B*C))])
    base=p([p(str(-c*k)),p(str(c*c))]); assert p.ellisoncurve(E,base)
    seen=set()
    for U in candidates(E,base,[],depth):
        y=U/c
        if y in seen or y<=0 or y>=1 or y==k or not small(y,bits):continue
        seen.add(y); d=k+y
        assert sq(1-y*y) and sq(1-c*d)
        ratio=sq(2*k/d) and sq(2*y/d); lift=sq((1+k)*(1+y))
        stats['candidates']+=1; stats['both_ratios']+=ratio;stats['lift']+=lift;stats['S']+=sq(1-d*d)
        if ratio and lift:
            stats['first_stage_and_H']+=1
            for e in (sqrtq(1-y*y),-sqrtq(1-y*y)):
                a=(y*c+k*e)/d;b=(y*c-k*e)/d
                assert sq(1-a*a) and sq(1-b*b) and sq(1+a*b) and sq(1-a*b)
                print('residual',a,b,c,d,sq(1-d*d),flush=True)
                if sq(1-d*d):print('signed output',signed_output(a,b,-d),flush=True)

def s_first(c,k,depth,bits,stats):
    # Both 1-y² and 1-(k+y)² are squares. Send y=-1 to infinity.
    A=2*k*(2-k); roots=(A/2,A/(2-k),-A/k); h,i,j=roots
    E=p.ellinit([0,-p(str(h+i+j)),0,p(str(h*i+h*j+i*j)),-p(str(h*i*j))])
    def mark(y):
        u=1/(1+y); return p([p(str(A*u)),p(str(A*u*u*sqrtq((1-y*y)*(1-(k+y)**2))))])
    marked=[mark(Q(0)),mark(-k)]
    seen=set()
    for base in marked:
        for U in candidates(E,base,[],depth):
            if not U:continue
            y=A/U-1;d=k+y
            if y in seen or not 0<y<1 or y==k or not small(y,bits): continue
            seen.add(y); assert sq(1-y*y) and sq(1-d*d)
            ratio=sq(2*k/d) and sq(2*y/d); lift=sq((1+k)*(1+y))
            H=sq(1-c*d) or sq(1+c*d)
            stats['candidates']+=1;stats['both_ratios']+=ratio;stats['lift']+=lift;stats['H']+=H
            if ratio and lift:
                stats['first_stage_and_S']+=1
                e=sqrtq(1-y*y);a=(y*c+k*e)/d;b=(y*c-k*e)/d
                assert sq(1-a*a) and sq(1-b*b) and sq(1+a*b) and sq(1-a*b)
                print('residual',a,b,c,d,H,flush=True)
                if H:print('signed output',signed_output(a,b,-d),signed_output(a,b,d),flush=True)

def fixed(a,b,depth,bits,stats):
    r=(a-b)/(1-a*b)
    if len(set((a,b,r)))!=3 or not r:return
    assert sq(1-a*a) and sq(1-b*b) and sq(1-a*b) and sq(1-a*r)
    E,h,pt=cubic((a,b,r)); base=pt(Q(0)); A=pt(a); seen=set()
    for U in candidates(E,base,[A],depth):
        c=-U/h
        if c in seen or abs(c)>=1 or not c or c in (a,b,r) or not small(c,bits):continue
        seen.add(c);assert all(sq(1-i*c) for i in (a,b,r)) and sq(1-a*(b+c)+b*c)
        stats['candidates']+=1
        if sq(1-c*c):
            stats['ordinary_fixed_triangles']+=1
            print('anchor triangle',a,b,c,flush=True)

if __name__=='__main__':
    mode, bound, depth, bits=sys.argv[1],*map(int,sys.argv[2:])
    stats=Counter()
    if mode in ('H','S'):
        axes=set()
        for n in range(2,bound+1):
            for m in range(1,n):
                if gcd(n,m)>1:continue
                u=Q(m,n); c=2*u/(1+u*u); k=(1-u*u)/(1+u*u)
                axes.update([(s*cc,kk) for cc,kk in [(c,k),(k,c)] for s in ((-1,1) if mode=='H' else (1,))])
        axes=sorted(axes,key=lambda t:(t[0].denominator,t))
    else:
        import pathlib
        tris=[tuple(map(Q,json.loads(row))) for row in pathlib.Path('twisted_triangles.jsonl').read_text().splitlines()]
        pairs={(a,b) for tri in tris for a in tri for b in tri if a!=b and a>0}
        from twisted_neighbours import fibre
        for n in range(2,bound+1):
            for m in range(1,n):
                if gcd(n,m)>1:continue
                u=Q(m,n); a=2*u/(1+u*u)
                bs=sorted(fibre(a,3,38),key=lambda z:z.denominator)
                pairs.update((a,b) for b in bs[:5] if a!=b)
        axes=sorted(pairs,key=lambda t:max(x.denominator for x in t))
    for i,(a,b) in enumerate(axes):
        if mode=='H':h_first(a,b,depth,bits,stats)
        elif mode=='S':s_first(a,b,depth,bits,stats)
        else: fixed(a,b,depth,bits,stats)
        stats['fibres']+=1
        if i%10==0:print('checkpoint',dict(stats),flush=True)
    print('total',dict(stats),flush=True)
