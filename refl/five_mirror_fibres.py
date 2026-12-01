"""Verify finite fibres on the ordinary chart and the compact projection residuals."""
import json
import sys
from functools import reduce
from itertools import combinations
from pathlib import Path
from flint import fmpz_mpoly as Poly, fmpz_mpoly_ctx as Context, fmpz_poly
from five_mirror_components import DIS, REG, plane_factors, rows
from five_mark_solve import singular


def assert_no_free_fibre(forms, guards):
    names=forms[0].context().names()
    ctx=Context.get(tuple(names[:-1]))
    coefficients=[]
    for form in forms:
        by={}
        for ex,c in form.to_dict().items():
            by.setdefault(ex[-1],{})[ex[:-1]]=c
        coefficients.extend(ctx.from_dict(co) for co in by.values())
    code=['LIB "primdec.lib";','ring R=0,('+','.join(names[:-1])+'),dp;',
          'ideal I='+','.join(map(str,coefficients))+';','ideal G=std(I);']
    for g in guards:
        code.append(f'if (dim(G)>=0) {{G=sat(G,ideal({g}));}}')
    code.extend(['print("@dimension "+string(dim(G)));','if(dim(G)>=0){print(G);}', 'print("@done");','quit;'])
    status,out=singular('\n'.join(code),360)
    print('free fibre',names,status,out.strip()[-900:],flush=True)
    assert status=='complete' and '@dimension -1' in out


def strip(p,guards):
    for g in guards:
        while p and not p%g:
            p=p//g
    return p


def compact_slice(key,data,factors):
    names=data['projection']
    ctx=Context.get(tuple(names))
    name='_'.join(map(str,key))
    raw=Poly((DIS/'.mirror-cache'/('raw_'+name+'.txt')).read_text(),ctx)
    assert all(not raw%f for f in factors)
    residual=strip(raw,factors)
    if residual.is_constant():return
    cs=residual.to_dict()
    rows=[fmpz_poly([cs.get((i,j),0) for i in range(residual.degrees()[0]+1)]) for j in range(residual.degrees()[1]+1)]
    assert reduce(fmpz_poly.gcd,rows).degree()==0
    Y,Z=data['middle_variable'],data['last_variable']
    ctx4=Context.get((*names,Y,Z))
    L,X,y,z=ctx4.gens()
    forms=[Poly(s,ctx4) for s in data['remaining']]
    q=2
    E=fmpz_poly([r(q) for r in rows])
    assert E.degree()==residual.degrees()[1]
    original=E.degree()
    # Res_y(Res_z(g_i,g_j), Res_z(g_k,g_l)) vanishes on all finite
    # common zeros. Preserve z- and y-degrees when specializing L.
    # Compute inner resultants once, before specialization.
    middle=[f for f in forms if f.degrees()[3]==0]
    active=[f for f in forms if f.degrees()[3]>0]
    for a,b in combinations(active,2):
        middle.append(a.resultant(b,3))
    assert len(middle)>=2
    guards=[L,1-L,X,X-1,X-L,X*X-L,y,y-1,y-L,y*y-L,X-y,X*y-L]
    middle=[strip(f,guards) for f in middle]
    at=[f.subs({'L':q}) for f in middle]
    assert all(f and f.degrees()[2]==g.degrees()[2] for f,g in zip(at,middle))
    for a,b in combinations(at,2):
        r=a.resultant(b,2)
        if not r:continue
        E=E.gcd(fmpz_poly([r[0,j,0,0] for j in range(r.degrees()[1]+1)]))
        if E.degree()==0:break
    print('residual fibre',key,original,'gcd degree',E.degree(), 'remaining', str(E)[:200], flush=True)
    assert E.degree()==0


def check(key):
    data=json.loads((REG/('mirror_'+'_'.join(map(str,key))+'.json')).read_text())
    factors=plane_factors(key)
    for f in factors:
        unit,pieces=f.factor()
        assert abs(unit)==1 and len(pieces)==1 and pieces[0][1]==1
    print('Q-irreducible plane factors',len(factors),flush=True)
    if key[0]==560:
        ctx=Context.get(('x','y','w'))
        x,y,w=ctx.gens()
        L=x*(1+2*y-y*y-x)
        spokes=[x,1+2*y-y*y-x,y*y]
        guards=[L,1-L,y,*[v for u in spokes for v in (u,u-1,u-L,u*u-L)],x-y*y,x*y*y-L]
        fs=[Poly(s,ctx) for s in data['remaining']]
        assert_no_free_fibre(fs,guards)
        resultant=Poly(data['resultant'],ctx)
        ctx2=Context.get(('x','y'))
        R=ctx2.from_dict({ij[:2]:v for ij,v in resultant.to_dict().items()})
        fs2=[ctx2.from_dict(f.to_dict()) for f in factors]
        assert all(not R%f for f in fs2)
        G=[ctx2.from_dict({ij[:2]:v for ij,v in g.to_dict().items()}) for g in guards]
        # A guard need not be irreducible.
        divs=[v for g in G for v,_ in g.factor()[1]]
        residual=strip(R,fs2+divs)
        print('anchored residual',residual.degrees(),flush=True)
        assert residual.is_constant()
        return
    names=data['projection']
    ctx=Context.get((*names,data['middle_variable'],data['last_variable']))
    L,x,y,z=ctx.gens()
    guards=[L,1-L,x,x-1,x-L,x*x-L]
    midctx=Context.get(ctx.names()[:-1])
    mid=[Poly(s,midctx) for s in data['resultant_of']]
    assert_no_free_fibre(mid,guards)
    assert_no_free_fibre([Poly(s,ctx) for s in data['remaining']],
                         [*guards,y,y-1,y-L,y*y-L,x-y,x*y-L])
    compact_slice(key,data,factors)


if __name__=='__main__':
    for k in sys.argv[1:]:
        print('checking',k,flush=True)
        check(tuple(map(int,k.split(','))))
