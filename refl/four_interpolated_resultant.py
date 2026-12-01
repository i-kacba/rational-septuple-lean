"""Recover a primitive bivariate resultant exactly on a degree-certified integer grid."""
import json,sys
from math import comb,factorial
from flint import fmpz_poly,fmpz_mpoly
from four_resultant_divisors import C,estimates
from four_height import EXCLUDED,tag
from four_piezas_plane import make_chart,make
from four_low_queue import ROOT

class IntegerGrid:
    def __init__(self,start,degree):
        self.x=range(start,start+degree+1)
        self.den=factorial(degree)
        self.w=[(-1)**(degree-i)*comb(degree,i) for i in range(degree+1)]
        line=[fmpz_poly([-x,1]) for x in self.x]
        self.levels=[]
        while len(line)>1:
            self.levels.append(line)
            line=[line[i]*line[i+1] if i+1<len(line) else line[i] for i in range(0,len(line),2)]
    def interp(self,vals):
        assert len(vals)==len(self.x)
        v=[fmpz_poly([a*b]) for a,b in zip(vals,self.w)]
        for node in self.levels:
            v=[v[i]*node[i+1]+v[i+1]*node[i] if i+1<len(v) else v[i] for i in range(0,len(v),2)]
        ans,rem=divmod(v[0],fmpz_poly([self.den]))
        assert not rem
        return ans

def bounded_column(remainder,modulus,bound,max_degree):
    # The unknown integer column equals its interpolation remainder modulo
    # the monic product of (r-y). Hence its constant coefficient is known
    # modulo the product of the y's. Recover it, subtract and divide by r.
    base=abs(modulus[0]);half=base//2
    assert base>2*bound
    column=[]
    while remainder:
        assert len(column)<=max_degree
        c=(remainder[0]+half)%base-half
        assert abs(c)<=bound
        column.append(c)
        q=(remainder[0]-c)//modulus[0]
        remainder=(remainder-q*modulus).right_shift(1)
    return fmpz_poly(column)

def specialize(f,y):
    # Horner in r at fixed integral y, leaving k.
    values=f.subs({'r':y}).to_dict()
    assert all(j==0 for i,j in values)
    return fmpz_poly([values.get((i,0),0) for i in range(max((i for i,j in values),default=-1)+1)])
def binary_resultant(a,b,m,n):
    if not a or not b:return 0
    i,j=a.degree(),b.degree()
    if i<m and j<n:return 0
    v=a.resultant(b)
    if i<m:v*=((-1)**n*b[j])**(m-i)
    if j<n:v*=a[i]**(n-j)
    return v
def run(row):
    directory=ROOT/row
    model=make(tuple(map(int,row.split(','))),*make_chart()[1:]);choice,_,_,fs=model
    assert [len(side) for side in fs]==[1,1]
    return interpolate(row,directory,choice,fs)

def interpolate(row,directory,choice,fs):
    from four_factored_resultant import coefficient_vector
    cs=[coefficient_vector(side[0],0,C) for side in fs]
    dad,dbd=len(cs[0])-1,len(cs[1])-1
    deg,divs=estimates(cs,dkms=choice[0]=='symmetric')
    original_divs=divs
    if choice[0]=='symmetric' and max(deg)>350:
        from four_resultant_divisors import translated_dkms_divisors
        divs=translated_dkms_divisors(cs,divs)
    elif choice[0]=='sibling' and max(deg)>1500:
        from four_resultant_divisors import piezas_boundary_divisors,piezas_degree_bounds
        divs=piezas_boundary_divisors(cs,divs)
        deg=piezas_degree_bounds(cs,deg)
    translated={str(g):n for g,n in divs}!={str(g):n for g,n in original_divs}
    bounds=[deg[j]-sum(int(g.degrees()[j])*n for g,n in divs) for j in (0,1)]
    gx=IntegerGrid(2,bounds[0])
    # The sum of the absolute coefficients of the Sylvester determinant
    # is bounded by the product of its row norms (expanding all choices
    # without the permutation restriction is an upper bound).
    norms=[sum(sum(map(abs,f.coeffs())) for f in side) for side in cs]
    height=norms[0]**dbd*norms[1]**dad
    # For an integral factor G of F, M(G) <= M(F) <= ||F||_1 (Mahler
    # measure). Applying the univariate binomial coefficient bound in each
    # coordinate bounds the coefficients of G by 2^(deg_k G+deg_r G) M(G).
    # Recover the much smaller residual directly after a translated bound.
    if translated:height <<= sum(bounds)
    base=1;points=0
    while base<=2*height and points<=bounds[1]:
        base*=3+points;points+=1
    short=points<bounds[1]+1
    gy=IntegerGrid(3,points-1 if short else bounds[1])
    print(row,'Sylvester degrees',deg,'after proved divisors',bounds,flush=True)
    records=directory/('translated_grid.jsonl' if translated else 'grid.jsonl');by={}
    if records.exists():
        with records.open('rb+') as saved:
            while True:
                pos=saved.tell();line=saved.readline()
                if not line:break
                if not line.endswith(b'\n'):
                    saved.truncate(pos);break
                y,cs0=json.loads(line)
                assert 3<=y<=3+bounds[1] and y not in by and len(cs0)<=bounds[0]+1
                if y in gy.x:by[y]=fmpz_poly(cs0)
    previous=directory/'grid.jsonl'
    if translated and previous.exists():
        old={str(g):n for g,n in original_divs}
        extra=[(g,n-old.get(str(g),0)) for g,n in divs if n>old.get(str(g),0)]
        with previous.open('rb') as saved:
            for line in saved:
                if not line.endswith(b'\n'):break
                y,co=json.loads(line)
                if y in by or y not in gy.x:continue
                fibre=fmpz_poly(co)
                for g,n in extra:
                    fibre,rem=divmod(fibre,specialize(g,y)**n);assert not rem
                assert fibre.degree()<=bounds[0];by[y]=fibre
    for y in gy.x:
        if y in by:continue
        cf=[[specialize(f,y) for f in side] for side in cs]
        divisors=[(specialize(g,y),n) for g,n in divs]
        vals=[]
        for x in gx.x:
            a,b=(fmpz_poly([f(x) for f in side]) for side in cf)
            v=binary_resultant(a,b,dad,dbd)
            d=1
            for g,n in divisors:d*=g(x)**n
            q,rem=divmod(v,d);assert not rem
            vals.append(q)
        by[y]=gx.interp(vals)
        with records.open('a') as out:out.write(json.dumps([y,list(map(int,by[y].coeffs()))])+'\n')
        if len(by)%25==0:print(row,'fibres',len(by),'/',len(gy.x),flush=True)
    if short:
        modulus=fmpz_poly([1])
        for y in gy.x:
            modulus*=fmpz_poly([-y,1])
            if not translated:
                for g,n in divs:by[y]*=specialize(g,y)**n
        cols=[bounded_column(gy.interp([by[y][i] for y in gy.x]),modulus,height,bounds[1] if translated else deg[1])
              for i in range(max(f.degree() for f in by.values())+1)]
    else:cols=[gy.interp([by[y][i] for y in gy.x]) for i in range(bounds[0]+1)]
    f=C.from_dict({(i,j):c for i,g in enumerate(cols) for j,c in enumerate(g.coeffs()) if c})
    assert f
    if short and not translated:
        for g,n in divs:
            f,rem=divmod(f,g**n);assert not rem
    from collections import Counter
    mcount=Counter({str(g):n for g,n in divs})
    # Strip recognizable high powers before multivariate factorization.
    k,r=C.gens()
    for axis in (0,1):
        # Remove factors depending on only one coordinate, by coefficient gcd.
        other=1-axis;by_axis={}
        for ij,v in f.to_dict().items():by_axis.setdefault(ij[other],{})[ij[axis]]=v
        content=fmpz_poly()
        for row_cf in by_axis.values():
            p=fmpz_poly([row_cf.get(i,0) for i in range(max(row_cf)+1)])
            content=content.gcd(p)
        if content.degree()>0:
            co=C.from_dict({(i,0) if axis==0 else (0,i):v for i,v in enumerate(content.coeffs()) if v})
            f=f//co
            for p,n in co.factor()[1]:mcount[str(p)]+=n
    for s in sorted(EXCLUDED|{str((r*r-1)*(r-1)**2*k*k-(2*r-1))}):
        g=fmpz_mpoly(s,C)
        while g and not f%g:
            f=f//g;mcount[str(g)]+=1
    # Many rows project to the same factors. A specialized division is a
    # quick filter. Only exact divisions in Z[k,r] enter the certificate.
    from four_height import load_rows
    known={s for m in load_rows().values() for _,s in m['factors']}
    for path in ROOT.glob('*/model.json'):
        if path.parent!=directory:
            try:known.update(json.loads(path.read_text())['forms'].values())
            except json.JSONDecodeError:continue
    if choice[0]=='symmetric':
        for path in ROOT.glob('*/dkms_model.json'):
            known.update(s.replace('U','k') for s in json.loads(path.read_text())['forms'].values())
    fibres={y:specialize(f,y) for y in (3,4)}
    for t in sorted(known):
        g=fmpz_mpoly(t,C)
        if min(g.degrees())<1:continue
        samples={y:specialize(g,y) for y in fibres}
        if any(v.degree()!=g.degrees()[0] or fibres[y]%v for y,v in samples.items()):continue
        while not f%g:
            f=f//g;mcount[str(g)]+=1
            for y,v in samples.items():fibres[y]=fibres[y]//v
    print(row,'factor residual',f.degrees(),len(f.coeffs()),flush=True)
    from four_fibre_factor import recover
    for g,n in recover(f):mcount[str(g)]+=n
    for side,coeffs in zip(fs,cs):
        assert side[0].to_dict()=={(i,*ij):c for i,cf in enumerate(coeffs) for ij,c in cf.to_dict().items()}
    # A homogeneous specialization outside the integer interpolation grid.
    polys=[(fmpz_mpoly(s,C),e) for s,e in mcount.items()]
    ratios=set()
    from fractions import Fraction
    samples=0
    for x,y in [(-3,-7),(-8,5),(11,-4),(37,19),(-13,-3),(17,-17),(11,5),(-23,11)]:
        a,b=[fmpz_poly([v(x,y) for v in side]) for side in cs]
        val=binary_resultant(a,b,dad,dbd);out=1
        for g,n in polys:out*=g(x,y)**n
        assert bool(val)==bool(out)
        if not out:continue
        ratios.add(Fraction(int(val),int(out)));samples+=1
        if samples==4:break
    assert samples==4 and len(ratios)==1
    forms={tag(s):s for s in mcount if s not in EXCLUDED}
    result=dict(row=row,choice=choice,forms=forms,pairs={tag(s):[[0,0,n]] for s,n in mcount.items() if s not in EXCLUDED},
        removed_plane_guards=sorted(set(mcount)&EXCLUDED),algorithm='exact integer interpolation after Sylvester divisor bounds',
        degree_bounds=deg,residual_bounds=bounds,proved_divisors=[(str(g),n) for g,n in divs],specialization_unit=str(ratios.pop()),
        removed_multiplicities={s:mcount[s] for s in set(mcount)&EXCLUDED},
        systems=[[str(f) for f in side] for side in fs])
    if short:result['bounded_columns']=dict(samples=points,coefficient_bound_bits=int(height).bit_length())
    path=directory/'model.json'
    if path.exists():assert set(json.loads(path.read_text())['forms'])==set(forms)
    else:
        from tempfile import NamedTemporaryFile
        from pathlib import Path
        with NamedTemporaryFile('w',dir=directory,delete=False) as out:
            tmp=out.name
            try:json.dump(result,out)
            except BaseException:
                Path(tmp).unlink(missing_ok=True)
                raise
        from os import replace
        replace(tmp,path)
    records.unlink(missing_ok=True)
    print(row,'certified',len(forms),'nonguard factors',flush=True)
    return result
def replay(row):
    from flint import fmpq_mpoly,fmpq_mpoly_ctx
    from four_factored_resultant import coefficient_vector
    m=json.loads((ROOT/row/'model.json').read_text())
    context=fmpq_mpoly_ctx.get(('h','k','r'))
    sides=[fmpq_mpoly(side[0],context) for side in m['systems']]
    cs=[coefficient_vector(f,0,C) for f in sides]
    degree,divs=estimates(cs,dkms=m['choice'][0]=='symmetric')
    if m['choice'][0]=='sibling' and list(degree)!=m['degree_bounds']:
        from four_resultant_divisors import piezas_degree_bounds
        degree=piezas_degree_bounds(cs,degree)
    if [(str(g),e) for g,e in divs]!=list(map(tuple,m['proved_divisors'])):
        from four_resultant_divisors import piezas_boundary_divisors,translated_dkms_divisors
        if m['choice'][0]=='symmetric':divs=translated_dkms_divisors(cs,divs)
        elif m['choice'][0]=='sibling':divs=piezas_boundary_divisors(cs,divs)
    assert list(degree)==m['degree_bounds'] and [(str(g),e) for g,e in divs]==list(map(tuple,m['proved_divisors']))
    checked=0
    for y in (3,-2,-3,5,7,-5):
        a,b=[f.subs({'r':y}) for f in sides]
        if a.degrees()[0]!=sides[0].degrees()[0] or b.degrees()[0]!=sides[1].degrees()[0]:continue
        raw=a.resultant(b,'h')
        if not raw:continue
        for key,t in m['forms'].items():
            [[i,j,e]]=m['pairs'][key];assert i==j==0
            projected=fmpq_mpoly(t,context).subs({'r':y});assert projected
            raw,rem=divmod(raw,projected**e);assert not rem
        for s in m['removed_plane_guards']:
            f=fmpq_mpoly(s,context).subs({'r':y})
            if f.is_constant():continue
            while not raw%f:raw=raw//f
        assert raw.is_constant(),(row,y,raw.degrees())
        print(row,'full k-polynomial resultant agrees at r =',y,flush=True)
        checked+=1
        if checked==2:break
    assert checked==2
if __name__=='__main__':
    if len(sys.argv)>2 and sys.argv[2]=='--replay':replay(sys.argv[1])
    else:run(sys.argv[1])
