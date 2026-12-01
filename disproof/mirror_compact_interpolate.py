"""Recover a projected factor over Q by univariate factorization and interpolation.

Candidates are matched by the whole specialized factor modulo 13. A final
characteristic-zero division certifies the factor even if a fibre was special.
"""
import json
import sys
from math import factorial
import flint
from mirror_unanchored_factors import ROOT, factors, strip
from mirror_planes import Pari


def raw_resultant(par,data,ctx):
    # Interpolate the integer Sylvester determinant in the spoke coordinate.
    # The degree bound comes from bihomogeneity in the two input forms.
    names=data['projection'];y=data['middle_variable'];zctx=flint.fmpz_mpoly_ctx.get((*names,y))
    L,V,Y=zctx.gens();guards=[L,1-L,V,V-1,V-L,V*V-L,Y,Y-1,Y-L,Y*Y-L,V-Y,V*Y-L]
    f,g=[par(str(strip(flint.fmpz_mpoly(t,zctx),guards))) for t in data['resultant_of']]
    l,v=map(par,names);y=par(y);df,dg=int(f.poldegree(y)),int(g.poldegree(y))
    degree=int(f.poldegree(v))*dg+int(g.poldegree(v))*df
    start=2
    for q in (f.polcoef(df,y),g.polcoef(dg,y)):
        # Only identically vanishing leading polynomials in L matter.
        content=par.gcd(list(q.Vec())) if q.variable()==l and len(q.Vec()) else q
        if content and v in content.variables():
            for t in par.nfroots(None,content):
                if t.denominator()==1 and int(t)>=start:start=int(t)+1
    values=[];width=0
    for t in range(start,start+degree+1):
        F,G=f.subst(v,t),g.subst(v,t)
        assert F.poldegree(y)==df and G.poldegree(y)==dg
        res=F.polresultant(G,y)
        vec=[int(c) for c in res.Vecrev()] if res else []
        values.append(vec);width=max(width,len(vec))
    for v0 in values:v0.extend([0]*(width-len(v0)))
    den=[factorial(i) for i in range(degree+1)];X=flint.fmpz_poly([0,1]);terms={}
    for i,vals in enumerate(zip(*values)):
        coeff=[];w=vals
        if not any(w):continue
        for j in range(degree+1):
            h,r=divmod(w[0],den[j]);assert not r;coeff.append(h)
            w=[b-a for a,b in zip(w,w[1:])]
            if not any(w):break
        poly=flint.fmpz_poly([])
        for j in range(len(coeff)-1,-1,-1):poly=poly*(X-(start+j))+coeff[j]
        terms.update({(i,j):int(c) for j,c in enumerate(poly.coeffs()) if c})
    raw=ctx.from_dict(terms);L,V=ctx.gens()
    return strip(raw,[L,1-L,V,V-1,V-L,V*V-L])


def recover(key):
    cache=ROOT/'disproof'/'.mirror-cache';cache.mkdir(exist_ok=True)
    data=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
    names=data['projection'];ctx=flint.fmpz_mpoly_ctx.get(tuple(names))
    par=Pari();par.allocatemem(128<<20,1024<<20,silent=True)
    path=cache/f'raw_{key}.txt'
    if path.exists():
        raw=flint.fmpz_mpoly(path.read_text(),ctx)
    else:
        raw=raw_resultant(par,data,ctx)
        path.write_text(str(raw))
    source=factors(key,13)
    # LC(raw) is divisible by the LC of its primitive divisors in Z[v][L].
    def leading(f):
        a,b=f.degrees()
        return flint.fmpz_poly([int(f[a,j]) for j in range(b+1)])
    lc=leading(raw);rdeg=raw.degrees()[0]; records=[]
    for f,m in sorted(source,key=lambda x:x[0].degrees()):
        a,b=f.degrees()
        if a<5:continue
        records.append([f,a,b,[],[]])
    var=par('z')
    print(key,'raw degree',raw.degrees(),'leading degree',lc.degree(),flush=True)
    t=1
    while records:
        t+=1
        if t>700:raise ValueError('too few separating fibres')
        if not lc(t)%13:continue
        h=raw.subs({names[1]:t})
        if h.degrees()[0]!=rdeg:continue
        H=flint.fmpz_poly([int(h[i,0]) for i in range(rdeg+1)])
        fac=H.factor()[1]
        for record in list(records):
            f,a,b,xs,ys=record
            reduced=f.subs({names[1]:t%13})
            if reduced.degrees()[0]!=a:continue
            w=[int(reduced[i,0]) for i in range(a+1)]
            candidates=[q for q,m in fac if q.degree()==a and q.leading_coefficient()%13 and
                        all((int(q[i])*w[-1]-v*int(q.leading_coefficient()))%13==0 for i,v in enumerate(w))]
            if len(candidates)!=1:continue
            q=candidates[0];scale,rem=divmod(lc(t),q.leading_coefficient());assert not rem
            xs.append(t);ys.append([int(scale*c) for c in q.coeffs()])
            if len(xs)<b+lc.degree()+1:continue
            polys=[]
            for column in zip(*ys):
                c=par.polinterpolate(xs,column,var)
                polys.append(flint.fmpz_poly([int(c.polcoef(i,var)) for i in range(int(c.poldegree(var))+1)]) if c else flint.fmpz_poly([]))
            g=flint.fmpz_poly([])
            for q in polys:g=g.gcd(q)
            terms={(i,j):int(v) for i,q in enumerate(polys) for j,v in enumerate((q//g).coeffs()) if v}
            result=ctx.from_dict(terms)
            assert result.degrees()==(a,b) and not divmod(raw,result)[1]
            records.remove(record)
            lab=f'{a}x{b}'; idx=0
            while True:
                file=cache/f'exact_{key}_{lab}_{idx}.txt'
                if not file.exists() or file.read_text()==str(result):break
                idx+=1
            file.write_text(str(result))
            print(key,lab,idx,'certified',len(xs),'fibres',flush=True)
    return cache


if __name__=='__main__':
    for key in sys.argv[1:]:recover(key)
