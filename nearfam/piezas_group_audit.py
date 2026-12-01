from itertools import combinations
from math import prod
from collections import Counter
from cypari2 import PariError
import json
import sys

from piezas_regular_audit import DIR, model, marking, P, s, t, x, branch_check


def relevant_combination(candidates, I, S, P0, D, add, mul):
    for j,Dj in D.items():
        for k in (-3,-2,2,3):
            name=(I,'translate',j,k)
            if name in candidates:
                yield name,add(Dj,mul(S,k))
        for sign in (1,-1):
            name=(I,'double-P0',j,sign)
            if name in candidates:
                yield name,add(mul(Dj,2),mul(P0,sign))
        for k,Dk in D.items():
            if j!=k:
                for sign in (1,-1):
                    name=(I,'double-D',j,k,sign)
                    if name in candidates:
                        yield name,add(mul(Dj,2),mul(Dk,sign))
    for j,k in combinations(D,2):
        for sign in (1,-1):
            for p0_sign in (1,-1):
                name=(I,'sum-P0',j,k,sign,p0_sign)
                if name in candidates:
                    yield name,add(add(D[j],mul(D[k],sign)),mul(P0,p0_sign))
    for sj,sk in ((1,1),(1,-1),(-1,1),(-1,-1)):
        name=(I,'triple-sum',sj,sk)
        if name in candidates:
            i,j,k=D
            yield name,add(add(D[i],mul(D[j],sj)),mul(D[k],sk))


def all_candidates():
    out=set()
    for I in combinations(range(6),3):
        D=tuple(i for i in range(6) if i not in I)
        out.update((I,'translate',j,k) for j in D for k in (-3,-2,2,3))
        out.update((I,'double-P0',j,sign) for j in D for sign in (1,-1))
        out.update((I,'double-D',j,k,sign) for j in D for k in D if j!=k for sign in (1,-1))
        out.update((I,'sum-P0',j,k,sign,p0_sign) for j,k in combinations(D,2) for sign in (1,-1) for p0_sign in (1,-1))
        out.update((I,'triple-sum',sj,sk) for sj in (-1,1) for sk in (-1,1))
    return out


def audit(core,pencil,shift,prime,candidates,record):
    p,q,ss,tt,v,root=model(core,pencil,shift,prime)
    labels=['a','b','c','d','e','f']
    def w(i,j):
        return root[tuple(sorted((i,j)))]
    unresolved=set()
    seen={}
    for I in combinations(range(6),3):
        a,b,c=(v[i] for i in I); h=a*b*c
        r1,r2,r3=a*b,a*c,b*c
        E2,E4,E6=r1+r2+r3,r1*r2+r1*r3+r2*r3,r1*r2*r3
        assert r1!=r2 and r1!=r3 and r2!=r3
        cache={}
        def add(P1,P2):
            if P1 is None:
                return P2
            if P2 is None:
                return P1
            x1,y1=P1; x2,y2=P2
            if x1==x2:
                if y1+y2==0:
                    return None
                lam=(3*x1*x1+2*E2*x1+E4)/(2*y1)
            else:
                lam=(y2-y1)/(x2-x1)
            x3=lam*lam-E2-x1-x2
            return x3,lam*(x1-x3)-y1
        def mul(Q,k):
            if not k or Q is None:
                return None
            key=(str(Q),k)
            if key in cache:
                return cache[key]
            if k<0:
                output=mul((Q[0],-Q[1]),-k)
            elif k==1:
                output=Q
            else:
                output=add(mul(Q,k//2),mul(Q,k-k//2))
            cache[key]=output
            return output
        S=(1,prod(w(j,k) for j,k in combinations(I,2))); P0=(0,h)
        D={j:(h*v[j],h*prod(w(i,j) for i in I)) for j in range(6) if j not in I}
        def check(Pnt):
            xx,yy=Pnt
            return yy*yy==(xx+r1)*(xx+r2)*(xx+r3)
        assert check(S) and check(P0) and all(check(f) for f in D.values())
        for key,Pt in relevant_combination(candidates,I,S,P0,D,add,mul):
            if Pt is not None:
                assert check(Pt)
                z=Pt[0]/h
            else:
                z=None
            if z is None or not z or z in v:
                unresolved.add(key)
                record['coincidences'][key]=None if z is None else '-zero-' if not z else labels[v.index(z)]
                continue
            record['coincidences'].pop(key,None)
            marker=(I,str(z))
            if marker not in seen:
                seen[marker]=[int(branch_check(f,ss,tt)[1]) if (f:=1+z*v[j]) else 0 for j in D]
            branches=seen[marker]
            record['branch'][key]=branches
            if sum(b>0 for b in branches)<2:
                unresolved.add(key)
    return unresolved


if __name__=='__main__':
    rows=json.loads((DIR/'census.json').read_text())
    label=int(sys.argv[1]) if len(sys.argv)>1 else 43
    core=marking(rows,label)
    candidates=all_candidates()
    record={'branch':{},'coincidences':{}}
    print('start',label,len(candidates),flush=True)
    charts=[('ratio',None,101),('ratio',None,211),('ratio',None,1009),('product',None,10009),('ratio',1,100003)]
    for pencil,shift,prime in charts:
        try:
            model(core,pencil,shift,prime)
        except (PariError,AssertionError) as exc:
            print('skipped invalid reduction', pencil,shift,prime,str(exc)[:90],flush=True)
            continue
        candidates=audit(core,pencil,shift,prime,candidates,record)
        print('chart',pencil,shift,prime,'still unresolved',len(candidates),'coincidences',len(record['coincidences']),flush=True)
    print('unresolved by kind',dict(Counter(key[1] for key in candidates)),flush=True)
    result={'unresolved':sorted(candidates),'branches':[(key,val) for key,val in sorted(record['branch'].items())],'coincidences':[(key,val) for key,val in sorted(record['coincidences'].items())]}
    (DIR/f'piezas_group_audit_{label}.json').write_text(json.dumps(result,indent=1)+'\n')
