"""Certify lower bounds by odd simple-projection discriminant orders on integral reductions."""
import json
import sys
from pathlib import Path
from flint import fmpz_mpoly as ZZPoly, fmpz_mpoly_ctx as ZZ, nmod_mpoly_ctx as FF, nmod_poly


def univar(f,i,p):
    a=[0]*(int(f.degrees()[i])+1)
    for ex,c in f.to_dict().items():
        assert ex[1-i]==0
        a[ex[i]]=int(c)
    return nmod_poly(a,p)


def bound(f,i,p):
    j=1-i
    r=f.resultant(f.derivative(i),i)
    assert r
    n=int(f.degrees()[i]); terms=f.to_dict()
    lc=nmod_poly([int(terms.get((n,k) if i==0 else (k,n),0)) for k in range(f.degrees()[j]+1)],p)
    disc=univar(r,j,p)
    while True:
        g=lc.gcd(disc)
        if g.degree()==0:break
        disc//=g
    remain=sum(h.degree() for h,m in disc.factor_squarefree()[1] if m%2)
    return dict(degree=n,odd=remain,genus_lower=1-n+(remain+1)//2)


def prove(h):
    for p in (101,103,107,109,113,127):
        ctx=FF.get(('x','y'),p)
        f=ctx.from_dict({ex:int(c)%p for ex,c in h.to_dict().items()})
        if f.degrees()!=h.degrees():continue
        fs=f.factor()[1]
        if len(fs)!=1 or fs[0][1]!=1:continue
        # An irreducible F_p curve with a smooth F_p point is geometrically integral.
        dx,dy=f.derivative(0),f.derivative(1);pt=None
        for u in range(p):
            g=f.subs({'x':u})
            if not g:continue
            for v,_ in univar(g,1,p).roots():
                v=int(v)
                if dx(u,v) or dy(u,v):pt=[u,v];break
            if pt:break
        if pt:return dict(p=p,point=pt,projections=[bound(f,i,p) for i in (0,1)])
    raise ValueError('no integral reduction')


if __name__=='__main__':
    base=ZZ.get(('x','y'))
    for s in Path(sys.argv[1]).read_text().splitlines():
        if not s.startswith('{'):continue
        rec=json.loads(s)
        for i,v in enumerate(rec['factors'],1):
            if v['guard']:continue
            proof=prove(ZZPoly(v['f'],base))
            print(json.dumps({k:rec[k] for k in ('row','axis','value','sign')}|dict(index=i,deg=v['deg'],**proof)),flush=True)
