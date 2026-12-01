"""Odd-degree Jacobian two-descent on the two genus-two quotients of the three classes."""
from itertools import chain
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import json, sys
from cypari2 import Pari
sys.path.insert(0,str(Path('../regconf').resolve()))
from double_piezas_genus2_rank import local_data, square_in_qp, reduce_mask, span
from four_dkms_quartic_descent import ROW, ROOT

def qclass(par,a,p):
    n=int(par.valuation(a,p));unit=a/par(p)**n
    u=int(par.Mod(unit,8 if p==2 else p).lift())
    if p==2:return n%2+2*(u//2)
    return n%2+2*int(pow(u,(p-1)//2,p)!=1)

def rank(sign):
    par=Pari();par.default('nbthreads',1);par.allocatemem(48<<20,256<<20,silent=True)
    x=par('x'); t=-sign*x
    f=sign*(t+1)*(9-t*t)*(t*t+6*t+1)
    assert f.pollead()==1
    roots=[par(sign),par(3*sign),par(-3*sign)]
    poly=t*t+6*t+1; field,theta=par.polredabs(poly,1)
    nf,bnf=par.nfinit(field),par.bnfinit(field,1)
    assert field==x*x-2 and not poly.subst(x,theta)
    assert bnf.bnf_get_no()==1 and par.bnfcertify(bnf)
    primes=sorted(set(map(int,par.factor(f.poldisc())[0]))|{2});assert primes==[2,3,7]
    locals={p:local_data(par,nf,p) for p in primes}
    ideals=[i for p in primes for i in locals[p][0]]
    units=[]
    for j in range(3):
        for z in (-1,*primes):
            row=[par(1)]*4;row[j]=par(z);units.append(row)
    for z in chain(bnf.bnf_get_fu(),[bnf.bnf_get_tu()[1]],par.bnfsunit(bnf,ideals)[0]):
        units.append([par(1),par(1),par(1),par.Mod(z,field)])
    def eval_at(z):
        return [z-r if z!=r else f.deriv().subst(x,r) for r in roots]+[z-theta]
    def norm_bits(es):
        n=prod(es[:3])*es[3].norm()
        return int(n<0)+sum((int(par.valuation(n,p))%2)<<(1+j) for j,p in enumerate(primes))
    cols=[norm_bits(v) for v in units];shift=len(primes)+1
    def real(es):
        value=es[3].lift()
        a,b=value.polcoef(0),value.polcoef(1)
        assert a*a!=2*b*b
        # If the two summands have opposite signs the larger absolute
        # summand determines the sign, using only rational comparisons.
        vals=[*es[:3],a if a*a>2*b*b else -b,a if a*a>2*b*b else b]
        return sum(int(z<0)<<j for j,z in enumerate(vals))
    # All five finite branch points are real, so J(R)/2 has dimension two.
    reals=span(real(eval_at(z)) for z in (par(a)/10 for a in range(-100,101)) if f.subst(x,z)>0)
    assert len(reals)==2
    for j,v in enumerate(units):cols[j]|=reduce_mask(real(v),reals)<<shift
    shift+=5
    data={}
    for p in primes:
        ideals,algclass,_=locals[p]
        def coord(es):
            return sum(qclass(par,a,p)<<(3*i) for i,a in enumerate(es[:3]))+(algclass(es[3])<<9)
        required=3+len(ideals)-1+2*int(p==2)
        samples=[];basis={}
        for z in chain(roots, (par(a)/b for b in (1,p,p*p,p**3) for a in range(-600,601) if b==1 or a%p)):
            y=f.subst(x,z)
            if y and not square_in_qp(par,y,p):continue
            v=coord(eval_at(z));res=reduce_mask(v,basis)
            if res:
                basis[res.bit_length()-1]=res;samples.append(str(z))
                if len(basis)==required:break
        print('sign',sign,'prime',p,'local image',len(basis),'/',required,flush=True)
        data[p]=dict(samples=samples,dimension=len(basis),required=required,pivots=list(basis.values()))
        assert len(basis)==required
        for j,v in enumerate(units):cols[j]|=reduce_mask(coord(v),basis)<<shift
        shift+=26
    dim=len(units)-len(span(cols));upper=dim-3
    print('sign',sign,'Selmer rank bound',upper,flush=True)
    return dict(model=str(f),quadratic_field=str(field),quadratic_root=str(theta),
                units=len(units),unit_coordinates=[[str(a) for a in v] for v in units],
                real_pivots=list(reals.values()),local=data,constraint_columns=cols,
                selmer_dimension_bound=dim,rank_upper=upper)

if __name__=='__main__':
    results={s:rank(s) for s in (1,-1)}
    (ROOT/ROW/'class_rank.json').write_text(json.dumps(results,indent=1))
