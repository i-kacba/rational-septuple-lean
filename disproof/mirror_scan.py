"""Component genera and modular Frobenius factors of the anchored mirror planes."""
import argparse
import json
from functools import reduce
from math import gcd
from pathlib import Path
from mirror_planes import ROWS, ROOT, Pari, sp, anchored, factors_for, paired_quotient
from mirror_genus import Projection
from cartier_factors import certify_integral, branch_lengths, packed_operations

def integral(par,f,x,y,p):
    # Any horizontal factor has the same degree in each full-degree fibre.
    # Intersecting subset sums often certifies transitivity without a full cycle.
    from cartier_factors import subset_sums
    fm=f*par.Mod(1,p);a,b=(int(f.poldegree(v)) for v in (x,y))
    if int(fm.poldegree(x))!=a or int(fm.poldegree(y))!=b:return False
    if reduce(par.gcd,[fm.polcoef(i,y) for i in range(b+1)]).poldegree(x)>0:return False
    D=set(range(1,b));smooth=False
    for k in range(p):
        h=fm.subst(x,k)
        if h.poldegree(y)==b: D &= subset_sums([int(q.poldegree(y)) for q,e in zip(*par.factor(h)) for _ in range(int(e))])
        if h and not smooth:
            for v in par.polrootsmod(h,p):
                if h.deriv(y).subst(y,v) or fm.deriv(x).subst(x,k).subst(y,v):smooth=True;break
        if not D and smooth:return True
    return False

def toric_basis(points):
    def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    pts=sorted(points)
    def half(ps):
        h=[]
        for a in ps:
            while len(h)>1 and cross(h[-2],h[-1],a)<=0:h.pop()
            h.append(a)
        return h[:-1]
    h=half(pts)+half(reversed(pts));edges=list(zip(h,h[1:]+h[:1]))
    return [(i,j) for i in range(1+max(x for x,y in pts)) for j in range(1+max(y for x,y in pts)) if all(cross(a,b,(i,j))>0 for a,b in edges)]

def toric_factors(par, f, u,y,p, *, linear_roots=None, square_cover_prym=False):
    a,b=map(int,(f.poldegree(u),f.poldegree(y))); stride=a*(p-1)+1;z=par('z')
    terms={(i,j):int(v) for i in range(a+1) for h in [f.polcoef(i,u)] for j in range(b+1) if (v:=h.polcoef(j,y))}
    if square_cover_prym:
        # In f(s²,y), the forms with odd first interior index are anti-invariant.
        # Pack f(u,y) itself and halve the even coefficient indices below.
        basis=[(i,j) for i,j in toric_basis([(2*i,j) for i,j in terms]) if i%2]
    else:
        basis=toric_basis(terms)
    packed=[0]*(a+stride*b+1)
    for (i,j),v in terms.items():packed[i+stride*j]=v
    conv,power=packed_operations(par);raw=power(conv(par.Polrev(packed,z),p),p-1,p)
    # Interior Newton monomials form a Cartier-stable subspace of the rectangle.
    # The other rectangle indices are never needed in the calculation on this subspace.
    # Keep one word per entry, including during elimination. A generic matrix
    # allocates a separate PARI object for every residue of the big planes.
    import cypari2
    import numpy as np
    lib=next((Path(cypari2.__file__).resolve().parents[1]/'cypari2.libs').glob('libpari*.so*'))
    if not hasattr(toric_factors,'ops'):
        for name,sig in [('Flm_transpose','G'),('Flm_indexrank','GL'),('Flm_inv','GL'),('Flm_mul','GGL'),('Flm_charpoly','GL'),('Flx_to_ZX','G')]:
            par.install(name,sig,name,str(lib))
        toric_factors.ops=[par(name) for name in ('Flm_transpose','Flm_indexrank','Flm_inv','Flm_mul','Flm_charpoly','Flx_to_ZX')]
    transpose,pivot,inv,mul,charpoly,lift=toric_factors.ops
    I,J=np.asarray(basis,dtype=np.int64).T
    if len(raw)>1000000 and p<65536:
        # Flx stores its variable descriptor before the field coefficients.
        # Preserve the PARI indexing without materializing millions of Python integers.
        from itertools import chain, islice
        coefficients=np.fromiter(chain([0],islice(raw,1,None)),dtype=np.uint16,count=len(raw))
    else:
        coefficients=np.asarray(raw.python(),dtype=np.int64)
    def column(i,j):
        s,t=p*I-i,p*J-j
        if square_cover_prym:s=s//2
        k=1+s+stride*t
        use=(s>=0)&(s<stride)&(t>=0)&(t<=b*(p-1))&(k<len(coefficients))
        return np.where(use,coefficients[np.clip(k,0,len(coefficients)-1)],0)
    cols=[column(i,j) for i,j in basis]
    def matrix(vectors):
        return transpose(transpose(par.Vec([par.Vecsmall(v.tolist()) for v in vectors])))
    rows,indices=pivot(matrix(cols),p)
    if not len(indices):return []
    rows=np.asarray(rows.python())-1; independent=[cols[i-1] for i in indices.python()]
    # Restrict to the image by solving V[rows] * A = M[rows] * V.
    C=mul(inv(matrix([v[rows] for v in independent]),p),
          mul(matrix([v[rows] for v in cols]),matrix(independent),p),p)
    chi=lift(charpoly(C,p))*par.Mod(1,p)
    factors=[]; lengths=branch_lengths(par,f.subst(u,u**2) if square_cover_prym else f,u,y,p)
    for q,e in zip(*par.factor(chi)):
        if not q.polcoef(0):continue
        v=par.Mod(q.variable(),q)
        if any(v**k==1 for k in lengths):continue
        factors.extend([int(q.poldegree())]*int(e))
        if linear_roots is not None and q.poldegree()==1:
            linear_roots.append(int(par.lift(-q.polcoef(0)/q.polcoef(1))))
    return factors

def main():
    opts=argparse.ArgumentParser(description=__doc__);opts.add_argument('--cache',type=Path);opts.add_argument('--range',default='0:27');opts.add_argument('--genus',action='store_true');opts.add_argument('--primes',default='');args=opts.parse_args()
    par=Pari();par.allocatemem(128<<20,512<<20,silent=True);par.default('nbthreads',1)
    chart=anchored(par); u,y=sp.symbols('u y');L=sp.Symbol('L'); shown={};start,end=map(int,args.range.split(':'))
    if args.cache:args.cache.mkdir(exist_ok=True)
    for row in [r for r in ROWS if r[0]==560][start:end]:
        key=','.join(map(str,row)); path=args.cache/(key+'.json') if args.cache else None
        if path and path.is_file(): parts=[(sp.sympify(v),n) for v,n in json.loads(path.read_text())]
        else:
            parts=factors_for(par,row,chart)
            if path:path.write_text(json.dumps([(str(g),e) for g,e in parts]))
        for i,(f,m) in enumerate(parts):
            for var,g in [(u,f),(L,paired_quotient(f))]:
                if g is None:continue
                F=par(str(g).replace('**','^'));V=next((v for v in F.variables() if str(v)==str(var)),None);Y=par('y')
                if V is None or F.poldegree(Y)<=0:continue
                dims=(int(F.poldegree(V)),int(F.poldegree(Y)));result=[key,i+1,str(var),dims,m]
                if args.genus:
                    try:result.append(Projection(par,F,Y,V).genus())
                    except (ArithmeticError,ValueError,TypeError) as err:result.append(str(err)[:110])
                for p in (int(n) for n in args.primes.split(',') if n):
                    try:result.append([p,certify_integral(par,F,V,Y,p),toric_factors(par,F,V,Y,p)])
                    except (ArithmeticError,ValueError,TypeError) as err:result.append([p,str(err)[:100]])
                print(json.dumps(result),flush=True)

if __name__=='__main__':main()
