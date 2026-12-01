"""Factor the exact resultant up to a nonzero rational unit using a primitive PRS.

factored_resultant(A,B,axis) returns irreducibles with their multiplicities
in the ring of the remaining coordinates. It takes integer/rational FLINT
multivariates. None denotes a zero resultant.
"""
from collections import Counter
from math import lcm
from flint import fmpq_mpoly_ctx, fmpz_mpoly_ctx, fmpz_poly

def coefficient_vector(f,at,C):
    scale=1
    for v in f.coeffs():scale=lcm(scale,int(v.denominator))
    parts=[{} for _ in range(int(f.degrees()[at])+1)]
    for ex,v in f.to_dict().items():parts[ex[at]][ex[:at]+ex[at+1:]]=int(v*scale)
    return [C.from_dict(d) for d in parts]


def irreducible_factors(poly):
    variables=[i for i,d in enumerate(poly.degrees()) if d>0]
    if len(variables)!=1:
        try:
            return poly.factor()[1]
        except OverflowError:
            # The integer wrapper can overflow when sorting factors of
            # equal degree with large coefficients. Use the rational wrapper.
            ctx=poly.context()
            Q=fmpq_mpoly_ctx.get(ctx.names())
            output=[]
            for f,m in Q.from_dict(poly.to_dict()).factor()[1]:
                den=lcm(*(int(c.denominator) for c in f.coeffs()))
                g=ctx.from_dict({ex:int(c*den) for ex,c in f.to_dict().items()})
                output.append((g.primitive()[1],m))
            return output
    # A specialized fibre can have coefficients above the machine-word
    # range used by the multivariate wrapper's factor sorting.
    at=variables[0]
    terms=poly.to_dict()
    ctx=poly.context()
    origin=(0,)*len(ctx.names())
    def powers(degree):
        return origin[:at]+(degree,)+origin[at+1:]
    univar=fmpz_poly([terms.get(powers(i),0) for i in range(poly.degrees()[at]+1)])
    return [(ctx.from_dict({powers(i):c for i,c in enumerate(f.coeffs()) if c}),m)
            for f,m in univar.factor()[1]]


def factored_resultant(A,B,axis):
    names=A.context().names()
    at=names.index(axis);C=fmpz_mpoly_ctx.get(names[:at]+names[at+1:])
    a,b=coefficient_vector(A,at,C),coefficient_vector(B,at,C)
    acc={};exp=Counter()
    def record(p,e):
        if not e or p.is_constant():return
        p=p.primitive()[1]
        if p.leading_coefficient()<0:p=-p
        # A leading coefficient reused through consecutive Euclidean steps
        # cancels before its polynomial is factored.
        h=str(p);exp[h]+=e
        if exp[h]:acc[h]=p
        elif h in acc:del acc[h]
    def content(cs):
        g=cs[-1]
        for v in cs[:-1]:
            if v:g=g.gcd(v)
            if g==1:break
        return g
    if not a or not b:return None
    while True:
        if len(a)<len(b):a,b=b,a
        m,n=len(a)-1,len(b)-1
        if not n:
            record(b[0],m);break
        u,v=a[-1],b[-1];common=u.gcd(v)
        mul=v//common;sub=u//common
        r=[mul*q-(sub*b[i-m+n] if i>=m-n else 0) for i,q in enumerate(a[:-1])]
        while r and not r[-1]:r.pop()
        if not r:return None
        l=len(r)-1;c=content(r)
        # At each of the n roots of B, c*R = mul*A. Account for
        # the leading coefficient of B in the product formula.
        record(v,m-l);record(mul,-n);record(c,n)
        a=[q//c for q in r]
    out={};multi=Counter()
    for name,p in acc.items():
        for f,e in irreducible_factors(p):
            if f.leading_coefficient()<0:f=-f
            k=str(f);multi[k]+=e*exp[name];out[k]=f
    assert all(v>=0 for v in multi.values())
    return [(out[k],n) for k,n in multi.items() if n]

