"""Imaginary-quadratic splitting of the exceptional (20,32) projection and its real locus."""
from pathlib import Path
import json
import ast
import re
import flint
from mirror_planes import Pari,ROOT


def split(F):
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True)
    l,u=map(p,['L','u']);z=p.varlower('e581')
    nf=p.nfinit(z*z+2);ctx=F.context();rows=[];xs=[]
    for t in range(2,200):
        h=F.subs({'u':t});H=sum(int(c)*l**i for (i,_),c in h.terms())
        # Specialization may split further; use only the generic factorization pattern.
        if not p.polisirreducible(H):continue
        ff=list(p.nffactor(nf,H)[0])
        if len(ff)==1:return None
        if len(ff)!=2 or ff[0].poldegree(l)!=10:continue
        h=ff[0]/ff[0].pollead(l);h1=ff[1]/ff[1].pollead(l)
        real=(h+h1)/2
        q=[int(p.lift(real.polcoef(i,l))) for i in range(11)]
        assert all(real.polcoef(i,l)==v for i,v in enumerate(q))
        xs.append(t);rows.append(q)
        if len(xs)==17:break
    assert len(xs)==17
    cols=[p.polinterpolate(xs,v,u) for v in zip(*rows)]
    A=ctx.from_dict({(i,j):int(v.polcoef(j,u)) for i,v in enumerate(cols) if v
                     for j in range(int(v.poldegree(u))+1) if v.polcoef(j,u)})
    B=((F-A*A)//2).sqrt();assert F==A*A+2*B*B
    return A,B


def main():
    key='581_601_613'
    models=json.loads((ROOT/'disproof'/'mirror_compact_planes.json').read_text())[key]
    ctx=flint.fmpz_mpoly_ctx.get(('L','u'))
    hits=0
    for name,equation in models.items():
        if not name.startswith('20x32_'):continue
        f=flint.fmpz_mpoly(equation,ctx)
        result=split(f)
        if result is None:continue
        hits+=1;A,B=result
        print('norm',A.degrees(),B.degrees(),flush=True)
        res=A.resultant(B,0);monic=res//int(res.leading_coefficient())
        assert monic*int(res.leading_coefficient())==res and monic.leading_coefficient()==1
        print('L-resultant gives monic degree',monic.degrees()[1],flush=True)
        lean=(ROOT/'lean'/'Disproof'/'MirrorNormPlane.lean').read_text()
        for name,value in [('plane',f),('realPart',A),('imagPart',B)]:
            m=re.search(r'def '+name+r' := matrix (\[.*?\])\n\n',lean,re.S)
            decoded=ctx.from_dict({(i,j):c for j,row in enumerate(ast.literal_eval(m[1]))
                                   for i,c in enumerate(row) if c})
            assert decoded==value or (name=='imagPart' and decoded==-value)
    assert hits==1


if __name__=='__main__':main()
