"""Identify the odd divisors and rational specialization exceptions of S3."""

import argparse
from fractions import Fraction
from pathlib import Path
import json

from flint import fmpq, fmpq_poly, fmpq_mpoly, fmpq_mpoly_ctx

from as039_s3 import H0, P, R0, curve, square_root, x, order


C = fmpq_mpoly_ctx.get(('r','eta'))
r,eta = C.gens()
DATA = Path('as039_generic.json')


def load():
    raw=json.loads(DATA.read_text())
    S=fmpq_mpoly(raw['base'],C)
    fs=[tuple(fmpq_mpoly(t,C) for t in a['functions']) for a in raw['radicands']]
    return S,fs


def radicand_orders(S,gs,q):
    a,b,d=gs
    u,v,w=[order(t,q) for t in (a,b,d)]
    if not S%q:
        return (min(2*u,2*v+1)-2*w,)
    p=min(u,v)
    n=order(a*a-b*b*S,q)-2*p
    return (p-w,p+n-w)


def reverse(f,n):
    return C.from_dict({(n-i,j):a for (i,j),a in f.to_dict().items()})


def odd_divisors(S,fs):
    where={}
    for f in (S,*[g for a,b,d in fs for g in (a*a-b*b*S,d)]):
        for g,_ in f.factor()[1]:
            if g.degrees()[0]>0:
                g=g/g.leading_coefficient()
                where[str(g)]=g
    out={}
    for q,g in where.items():
        vals=[radicand_orders(S,row,g) for row in fs]
        if any(v%2 for row in vals for v in row):
            out[q]=dict(degrees=list(map(int,g.degrees())),orders=vals)
    rec=reverse(S,4)
    gs=[]
    for a,b,d in fs:
        n=max(a.degrees()[0],b.degrees()[0]+2,d.degrees()[0])
        gs.append((reverse(a,n),reverse(b,n-2),reverse(d,n)))
    orders=[radicand_orders(rec,row,r) for row in gs]
    return out,orders


def even_model(f):
    assert all(j%2==0 for _,j in f.to_dict())
    return C.from_dict({(i,j//2):a for (i,j),a in f.to_dict().items()})


def univariate(f,axis):
    if not f:
        return fmpq_poly()
    co={e[axis]:a for e,a in f.to_dict().items() if e[1-axis]==0}
    assert len(co)==len(f.to_dict())
    return fmpq_poly([co.get(i,0) for i in range(max(co)+1)])


def bad_polynomial(G,axis):
    D=G.discriminant(axis)
    n=G.degrees()[axis]
    L=C.from_dict({(0,j) if axis==0 else (i,0):a for (i,j),a in G.to_dict().items() if (i,j)[axis]==n})
    return univariate(D*L,1-axis)


def exceptions(G,axis):
    b=bad_polynomial(G,axis)
    assert b
    print('discriminant/leading product',axis,b.degree(),flush=True)
    roots=[]
    factors=b.factor()[1]
    for f,m in factors:
        if f.degree()!=1:
            continue
        v=Fraction(str(-f[0]/f[1]))
        root=square_root(v) if axis==0 else v
        params=[] if root is None else sorted({root,-root}) if axis==0 else [root]
        roots.append(dict(root=str(v),multiplicity=int(m),rational_parameters=list(map(str,params))))
    return roots,[[f.degree(),int(m)] for f,m in factors]


def classify(axis):
    S,gs=load()
    divisors,at_inf=odd_divisors(S,gs)
    print('generic divisors',[(v['degrees'],v['orders']) for v in divisors.values()],
          'infinity',at_inf,flush=True)
    F={}
    for key,v in divisors.items():
        which=[label for label,row in zip(('A','B'),v['orders']) if any(k%2 for k in row)]
        assert len(which)==1 and which[0] not in F
        F[which[0]]=even_model(fmpq_mpoly(key,C))
    result=dict(generic_divisors=divisors,infinity=at_inf,specializations={},axis=axis)
    root_sets={}
    for k,g in F.items():
        roots,degs=exceptions(g,axis)
        root_sets[k]=roots
        result['specializations'][k]=dict(roots=roots,factor_degrees=degs)
        print(k,axis,'rational roots',roots,flush=True)
    common=univariate(F['A'].resultant(F['B'],axis),1-axis)
    print('A/B resultant',axis,common.degree(),flush=True)
    result['common_branch_resultant']=[dict(root=str(-f[0]/f[1]),multiplicity=int(m),
                                            rational_parameter=(str(v) if (v:=square_root(str(-f[0]/f[1])) if axis==0 else Fraction(str(-f[0]/f[1]))) is not None else None))
                                       for f,m in common.factor()[1] if f.degree()==1]
    if axis==1:
        base=even_model(S)
        bad=bad_polynomial(base,1)*univariate(base.subs({'eta':0}),0)
        singular={}
        for g,_ in bad.factor()[1]:
            if g.degree()==1:
                z=-g[0]/g[1]
                specialized=univariate(S.subs({'r':z}),1)
                singular[str(z)]=sum(f.degree() for f,m in specialized.factor()[1] if m%2)
        result['quartic_cover_exceptions']=singular
    for sign in sorted({s for z in root_sets['A'] for s in z['rational_parameters']}):
        value=P(sign)
        # These are precisely the explicit octad axes and missing base charts.
        guard = value in (0,-1,1,-3,3) if axis==0 else value in (0,-1,1)
        if guard:
            continue
        try:
            c=curve('exception='+sign,x,value) if axis==0 else curve('exception='+sign,value,x)
        except (ValueError, ZeroDivisionError, AssertionError) as ex:
            c=dict(status='exceptional model',error=str(ex))
        result.setdefault('A_exception_replays',{})[sign]=c
    return result


def all_bad_eta():
    from itertools import combinations

    S,gs=load()
    factors={}
    for f in (S,*[g for a,b,d in gs for g in (a*a-b*b*S,d)]):
        for g,_ in f.factor()[1]:
            if not g.degrees()[0]:
                continue
            g=g/g.leading_coefficient()
            factors[str(g)]=g
    F=list(factors.values())
    out={}
    polys=[(f'discriminant {i}',bad_polynomial(f,0)) for i,f in enumerate(F)]
    polys.extend((f'intersection {i},{j}',univariate(F[i].resultant(F[j],0),1))
                 for i,j in combinations(range(len(F)),2))
    for tag,q in polys:
        assert q
        if q.degree():
            roots=[str(-f[0]/f[1]) for f,m in q.factor()[1] if f.degree()==1]
            out[tag]=dict(degree=q.degree(),rational_roots=roots)
    vals=sorted({Fraction(v) for rec in out.values() for v in rec['rational_roots']})
    print('all critical eta',list(map(str,vals)),flush=True)
    return dict(support=list(factors),tests=out,rational_etas=list(map(str,vals)))


def level():
    S,fs=load()
    a,b,d=fs[0]
    A0=fmpq('127021672801/4061895289')
    u0,v0=fmpq(R0),fmpq(H0)
    z=A0*d-a
    assert b(u0,v0)
    F=z*z-b*b*S
    factors=F.factor()[1]
    records=[]
    for g,m in factors:
        zero=g(u0,v0)==0
        print('A0 level',[int(e) for e in g.degrees()],int(m),zero,flush=True)
        if zero:
            assert g.derivative(0)(u0,v0) or g.derivative(1)(u0,v0)
            records.append(dict(level_polynomial=str(g),degrees=list(map(int,g.degrees())),multiplicity=int(m)))
    assert len(records)==1
    a1,b1,d1=fs[1]
    n,q=a1*b+b1*z,d1*b
    assert q(u0,v0) and n(u0,v0)/q(u0,v0)==fmpq('52198263049/688695049')
    rec=records[0]
    rec['B']=list(map(str,(n,q)))
    rec['invariant_plane']=str(even_model(fmpq_mpoly(rec['level_polynomial'],C)))
    return rec


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=('eta','r','level','support'))
    args=ap.parse_args()
    if args.mode=='level':
        result=level()
    elif args.mode=='support':
        result=all_bad_eta()
    else:
        result=classify(0 if args.mode=='eta' else 1)
    Path(f'as039_fibres_{args.mode}.json').write_text(json.dumps(result,indent=1)+'\n')
