"""Kummer characters and geometric genera above the normalized projection components."""
import json
import sys
from pathlib import Path
from flint import fmpz_mpoly as Poly, fmpz_mpoly_ctx as Context
from cypari2 import Pari
from five_mirror_components import DIS, REG, plane_factors, rows

sys.path.insert(0,str(DIS))
from mirror_genus import Projection
from mirror_scan import integral


def axis_model(key, f):
    ctx = Context.get(('L','y'))
    L,y = ctx.gens()
    if key[0]==560:
        # Reduce f(u,y) modulo u²-(1+2y-y²)u+L. A nonzero
        # linear remainder gives a rational inverse from (L,y).
        c = 1+2*y-y*y
        a = b = ctx.constant(0)
        ds = f.degrees()
        for i in reversed(range(ds[0]+1)):
            co = ctx.from_dict({(0,j):f[i,j] for j in range(ds[1]+1) if f[i,j]})
            a,b = c*a+b,co-L*a
        assert a
        F = b*b+c*a*b+L*a*a
    else:
        F = ctx.from_dict(f.to_dict())
    fs = F.factor()[1]
    assert len(fs)==1 and fs[0][1]==1
    return fs[0][0]


def collect(key, index):
    p = Pari()
    p.default('nbthreads',1)
    p.allocatemem(128<<20, 900<<20, silent=True)
    # profile() uses the Newton polygons at three rational fibres only.
    # The Linux-specific PARI extension in genus() is unnecessary here.
    Projection.fast_gcd = None
    F = axis_model(key,plane_factors(key)[index-1])
    ctx = F.context()
    L,y = ctx.gens()
    x,z = map(p,('L','y'))
    pol = p(str(F))
    pr = Projection(p,pol,x,z)
    odds = []
    for t in (0,1,None):
        counts = pr.profile(t)
        odds.append(sum(n for e,n in counts.items() if e%2))
    # An odd branch order certifies geometric nonsquareness directly.
    # The unramified characters require a split equation or a good
    # geometrically integral reduction of the entire pulled-back curve.
    models = [(L**2,ctx.constant(1)),(1-L**2,ctx.constant(1)),(ctx.constant(1),1+L**2)]
    answer = []
    out = {'key':key,'index':index,'odd_0_1_infty':odds}
    for (num,den),odd in zip(models,(odds[0]+odds[2],odds[1]+odds[2],odds[0]+odds[1])):
        if odd:
            answer.append({'status':'geometrically nonsquare','odd_branch_places':odd})
            continue
        degree=F.degrees()[0]
        lifted = ctx.constant(0)
        co = [ctx.from_dict({(0,j):c for (i,j),c in F.to_dict().items() if i==n}) for n in range(degree+1)]
        for i,h in enumerate(co):
            lifted += h*num**i*den**(degree-i)
        curves=[v for v,m in lifted.factor()[1] if v.degrees()[1]>0]
        if len(curves)==2:
            answer.append({'status':'square in Q(C)'})
            continue
        assert len(curves)==1
        if key==(560,603,610) and index==2 and den!=1:
            twisted=sum(h*(1-2*L*L)**(degree-i) for i,h in enumerate(co))
            ff=[v for v,m in twisted.factor()[1] if v.degrees()[1]>0]
            assert len(ff)==2
            answer.append({'status':'minus two times a square in Q(C)'})
            continue
        h=p(str(curves[0])); good=None
        for q in (7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            if integral(p,h,x,z,q) or integral(p,h,z,x,q):
                good=q;break
        answer.append({'status':'geometrically nonsquare' if good else 'nonsquare over Q(C), geometric character unresolved','prime':good})
    out['characters_L_1-L_(1-L)/L']=answer
    print(json.dumps(out),flush=True)


if __name__=='__main__':
    rows_by_key=rows(DIS/'mirror_components.tsv')
    for arg in sys.argv[1:]:
        key=tuple(map(int,arg.split(',')))
        for c in rows_by_key:
            if c['row']==arg and (c['status']=='open' or 'imaginary norm' in c['status']):
                collect(key,int(c['component']))
