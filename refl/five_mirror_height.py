"""Exhaust the H(L)<=10^6 box on the eleven retained mirror components."""
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd,isqrt
import json
import subprocess
import sys
from pathlib import Path
from flint import fmpq, fmpq_mpoly, fmpq_mpoly_ctx, fmpq_poly
from five_mirror_components import DIS, REG, plane_factors, rows
from five_mirror_covers import axis_model
from four_height import ratroots, root
from mirror_models import verify,regular


def coeffs(f, at):
    values=f.subs({n:fmpq(q.numerator,q.denominator) for n,q in zip(f.context().names(),at)})
    if not values:return fmpq_poly([])
    return fmpq_poly([values[(*([0]*len(at)),i)] for i in range(values.degrees()[-1]+1)])


def multiple(forms,at):
    h=reduce(fmpq_poly.gcd,(coeffs(f,at) for f in forms))
    assert h, ('free fibre',at)
    return ratroots(h)


def axes(height):
    cap=isqrt(height); result=set()
    for b in range(1,cap):
        for a in range(1,isqrt(cap*cap-b*b)+1):
            c=isqrt(a*a+b*b)
            if c*c==a*a+b*b and gcd(a,b)==1:
                result.add((Fraction(b*b,c*c),Fraction(a,b)))
    return sorted(result)


def main():
    height=10**6
    box=axes(height)
    output={}
    for record in rows(REG/'five_mark_posdim.tsv'):
        full=tuple(map(int,record['configuration'].split(',')))
        key=tuple(map(int,record['inherited_row'].split(',')))
        flags=rows(DIS/'mirror_components.tsv');fs=plane_factors(key)
        data=json.loads((REG/record['system_file']).read_text())
        anchored=key[0]==560
        names=('x','y','w') if anchored else (*data['projection'],data['middle_variable'],data['last_variable'])
        ctx=fmpq_mpoly_ctx.get(names); forms=[fmpq_mpoly(s,ctx) for s in data['remaining']]
        mid=[] if anchored else [fmpq_mpoly(s,fmpq_mpoly_ctx.get(names[:-1])) for s in data['resultant_of']]
        log={}
        for i in [int(c['component']) for c in flags if c['row']==record['inherited_row'] and c['status']=='open']:
            if key==(560,603,610) and i==2:continue
            plane=fs[i-1]
            F=axis_model(key,plane)
            F=fmpq_mpoly_ctx.get(F.context().names()).from_dict(F.to_dict())
            physical_plane=fmpq_mpoly_ctx.get(('x','y')).from_dict(plane.to_dict()) if anchored else None
            nroot=npairs=nboard=0
            for L,t in box:
                for y in multiple([F],(L,)):
                    nroot+=1
                    if anchored:
                        if not y:continue
                        Xs=ratroots(fmpq_poly([fmpq(L.numerator,L.denominator),fmpq(str(-(1+2*y-y*y))),1]))
                        proposals=[(x,y*y,(x,y)) for x in Xs if not physical_plane(fmpq(str(x)),fmpq(str(y)))]
                    else:
                        if not root(y) or y in (1,L) or y*y==L:continue
                        vals=multiple(mid,(L,y))
                        proposals=[(y,v,(L,y,v)) if names[1]=='u' else (v,y,(L,y,v)) for v in vals]
                    for U,V,at in proposals:
                        if not root(U) or not root(V):continue
                        if U in (1,L) or V in (1,L,U) or U*V==L or U*U==L or V*V==L:continue
                        npairs+=1
                        for W in multiple(forms,at):
                            if not root(W):continue
                            nboard+=1
                            board=verify(t,L,(U,V,W))
                            if board and regular(board[0],full[1:]):
                                for sign in (-1,1):
                                    entries=[sign*Fraction(v) for v in board[0]]
                                    assert len(set(entries))==7 and all(entries) and all(root(1+a*b) is not None for a,b in combinations(entries,2))
                                    print('SEPTUPLE',entries,flush=True)
                                    subprocess.run([sys.executable,str(REG.parent/'lean'/'make_submission.py'),*map(str,entries),'--out','FiveMirrorSubmission.lean'],check=True)
                                raise SystemExit(0)
            log[i]=dict(rational_first_fibres=nroot,guarded_middle=npairs,square_last=nboard,ordinary_septuples=0)
        output[record['configuration']]=log
        print(full,log,flush=True)
    Path('five_mirror_height.json').write_text(json.dumps(dict(height=height,positive_axes=len(box),rows=output),indent=2)+'\n')


if __name__=='__main__':main()
