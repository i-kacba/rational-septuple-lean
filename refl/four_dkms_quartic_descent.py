"""Square classes of the binary forms on the quotient of 315,561,596,597 by r -> 1/r."""
from functools import reduce, lru_cache
from itertools import combinations,product
from math import prod, isqrt
from operator import xor
from fractions import Fraction
from cypari2 import Pari
import sympy as sp
import json
from four_low_queue import ROOT
from four_dkms_rank_one_spare import ROW, IDENT

def forms(a,b):
    return (a,a+b,3*a-b,3*a+b,a*a+6*a*b+b*b,a*a+8*a*b-b*b,27*a**3+a*a*b-11*a*b*b-b**3)

conditions=((0,1,4),(2,3,5),(3,4,5,6))
degrees=(1,1,1,1,2,2,3)
primes=(2,3,7)
def compatible(values):
    return all(not reduce(xor,(values[i] for i in eq),0) for eq in conditions)

def local(prime):
    # Square classes are encoded by valuation parity, followed by unit bits.
    # For p=2, the four odd residues 1,3,5,7 form a Klein group in this encoding.
    chars=range(8 if prime==2 else 4)
    seen=set()
    def visit(a,b,j,inverse):
        vals=[]
        for f in forms(a,b):
            e=0
            while f and f%prime==0:
                e+=1;f//=prime
            if not f or e+(2 if prime==2 else 0)>=j:vals.append(None);continue
            unit=(f%8)//2 if prime==2 else int(pow(f%prime,(prime-1)//2,prime)!=1)
            vals.append(2*unit+e%2)
        unknown=[i for i,v in enumerate(vals) if v is None]
        if len(unknown)<=1:
            for c in chars if unknown else [0]:
                if unknown:vals[unknown[0]]=c
                if compatible(vals):seen.add(tuple(v%2 for v in vals))
            return
        assert j<30
        for k in range(prime):
            h=k*prime**j
            visit(a if inverse else a+h,b+h if inverse else b,j+1,inverse)
    for a in range(prime):visit(a,1,1,False)
    visit(1,0,1,True)
    return sorted(seen)

def squareclasses():
    x=sp.Symbol('x');fs=forms(x,1);pr=set();signs=set()
    for f,g in combinations(fs,2):pr.update(sp.factorint(abs(sp.resultant(f,g,x))))
    assert pr==set(primes)
    intervals=sp.polys.polytools.intervals(prod(fs),eps=sp.Rational(1,10000));ends=[(a,b) for (a,b),m in intervals];assert all(b<c for (_,b),(c,_) in zip(ends,ends[1:]))
    for v in [ends[0][0]-1,*[(b+c)/2 for (_,b),(c,_) in zip(ends,ends[1:])],ends[-1][1]+1]:
        signs0=tuple(int(z<0) for z in map(Fraction,forms(v,1)))
        if compatible(signs0):signs.add(signs0)
    local_choices=[local(p) for p in primes]
    print('local possibilities',len(signs),list(map(len,local_choices)),flush=True)
    return sorted({tuple((-1)**s*prod(p**e for p,e in zip(primes,exps)) for s,*exps in zip(*v)) for v in product(signs,*local_choices)})

def quartic_tests(classes):
    x=sp.Symbol('x');fs=forms(x,1);p=Pari();p.default('nbthreads',1)
    p.allocatemem(48<<20,512<<20,silent=True)
    @lru_cache(None)
    def check(subset,d):
        f=p(str(sp.expand(d*prod(fs[i] for i in subset))).replace('**','^'));E=p.ellinit(p.ellfromeqn(p('y')**2-f)).ellminimalmodel()[0]
        rank=list(map(int,E.ellrank()[:2]))
        if rank[1]:return None
        tors=int(E.elltors()[0]);lead=int(f.pollead())
        infinity=int(lead>0 and isqrt(abs(lead))**2==lead)*2
        points={tuple(Fraction(str(v)) for v in pt) for pt in p.hyperellratpoints(f,1000)}
        assert all(p(str(b))**2==f.subst('x',p(str(a))) for a,b in points)
        if len(points)+infinity!=tors:return None
        return dict(indices=subset,twist=d,model=list(map(int,E[:5])),rank=rank,torsion=tors,infinity=infinity,points=sorted({str(u) for u,y in points}))
    resolved={};open_classes=[]
    subsets=[s for n in (4,3,2) for s in combinations(range(7),n) if sum(degrees[i] for i in s)==4 and any(degrees[i]==1 for i in s)]
    for v in classes:
        for s in subsets:
            d=prod(v[i] for i in s);d=(-1 if d<0 else 1)*prod(pr for pr in primes if sp.factorint(abs(d)).get(pr,0)%2)
            proof=check(s,int(d))
            if proof:
                resolved[v]=proof;break
        else:open_classes.append(v)
    return resolved,open_classes

def check_projection(finite_candidates):
    from four_expensive_mixed import source, decode
    from four_dkms_sieve import mp_roots
    from flint import fmpq
    from four_height import R, fmpq_mpoly, fmpq_poly, ratroots, root
    p=Pari();p.allocatemem(48<<20,512<<20,silent=True)
    x=p('z');t=14+8*x
    s=(164-t*t)/(10*t-124)
    a=-(t-6)**3/(32*(t-14)*(5*t-62))
    y=p('y');r=p.Mod(y,y*y-s*y+1);U=a/r
    path=ROOT/ROW;model=json.loads((path/'dkms_model.json').read_text())
    assert not p(model['forms'][IDENT].replace('U','u')).subst('r',r).subst('u',U)
    d_formula=json.loads((path/'rank_one_spare.json').read_text())['d']
    d=p(d_formula.replace('z','v').replace('y','u')).subst('v',r).subst('u',U)
    _,_,D,lmn,_,_,_,_=source(ROW)
    def at(f):
        return sum(p(str(c))*d**i*U**j*r**k for (i,j,k),c in f.to_dict().items())
    L,M,N=map(at,lmn)
    raw=(s*s-4,(at(D)/r**2).lift(),((M*M-4*L*N)/(L*L*r*r)).lift())
    values=forms(x,1)
    def rat_roots(f):
        assert f
        if f.poldegree(x)<=0:return set()
        return set(ratroots(fmpq_poly([fmpq(str(f.polcoef(i,x))) for i in range(f.poldegree(x)+1)])))
    special_x=set(map(Fraction,finite_candidates))
    rational_functions=[s,a,(d/r).lift()]
    for q,indices in zip(raw,conditions):
        assert q.poldegree(y)==0
        square=q/prod(values[i] for i in indices)
        assert square.issquare()
        rational_functions.extend([square,q])
    for q in rational_functions:
        if q.type()=="t_POL" and q.variable()==y:
            assert q.poldegree(y)==0
            q=q.polcoef(0,y)
        special_x.update(rat_roots(q.numerator()) | rat_roots(q.denominator()))
    # A different common exterior d either comes from another resultant
    # or gives nullity at least two in the Sylvester matrix for this pair.
    # In the latter case the determinant and both first derivatives vanish.
    # The simple factor can therefore admit it only at an intersection or a singularity.
    assert model['pairs'][IDENT]==[[0,1,1]]
    plane={i:fmpq_mpoly(q.replace('U','k'),R) for i,q in model['forms'].items()}
    F=plane.pop(IDENT);exceptional_r=set()
    for f in (*plane.values(),F.derivative('k')):
        res=F.resultant(f,'k');assert res
        coeff=res.to_dict();exceptional_r.update(ratroots(fmpq_poly([coeff.get((0,j),0) for j in range(res.degrees()[1]+1)])))
    # The conic coordinate is t=w-5s where w^2=25s^2+124s+164.
    # Both t=infinity and the finite pole of s map to s=infinity.
    assert s.numerator().poldegree(x)>s.denominator().poldegree(x)
    for xx in special_x:
        v=p(str(xx))
        if not s.denominator().subst(x,v):continue
        ss=Fraction(str(s.subst(x,v)));delta=root(ss*ss-4)
        if delta is not None:exceptional_r.update(((ss+delta)/2,(ss-delta)/2))
    fibres=[]
    for rr in sorted(exceptional_r):
        if rr in (-1,0,1):
            fibres.append(dict(r=str(rr),status='chart guard'));continue
        roots=mp_roots(F,rr)
        if not roots:
            fibres.append(dict(r=str(rr),status='no rational U'))
        for u in roots:
            traces=decode(ROW,rr,u)
            assert not any(v['ordinary'] and v['marks'] and v['squares']==21 for v in traces)
            fibres.append(dict(r=str(rr),U=str(u),trace=traces))
    return dict(binary_forms=list(map(str,forms(sp.Symbol('a'),sp.Symbol('b')))),
                square_products=conditions,quotient_coordinate='x=(t-14)/8, t=w-5s, s=r+1/r, A=rU, 32(s+2)A=17s^2+92s+132+(3s+10)w',
                normalized_square_ratios=[str(q/prod(values[i] for i in eq)) for q,eq in zip(raw,conditions)],
                special_x=sorted(map(str,special_x)),exceptional_r=sorted(map(str,exceptional_r)),fibres=fibres)

if __name__=='__main__':
    cs=squareclasses();done,todo=quartic_tests(cs)
    candidates=sorted({x for proof in done.values() for x in proof['points']})
    rec=check_projection(candidates)
    rec.update(rank_zero_classes=[dict(classes=v,**proof) for v,proof in done.items()],
               open_classes=todo,rank_zero_abscissas=candidates)
    print(len(cs),'classes,',len(todo),'open;',len(rec['fibres']),'exceptional fibres')
    (ROOT/ROW/'quartic_descent.json').write_text(json.dumps(rec,indent=1))
