"""One regular fourth through the shared pair and one regular fifth through all four omitted entries."""
from four_mark_omissions import ROOT, sp, Pari
from flint import fmpz_mpoly_ctx,fmpz_mpoly
import json

def fifth_plane():
    _,B,t = sp.field('B,t',sp.QQ)
    A = (t*t*B*B+(6*t+4)*B-(3+4*t))/(4*(t+1)**3)
    S = A-B
    p = -2*(A+S)-4*A*t
    q = (A+S)**2-4*(A+A*S+A*t)
    e4 = -(3+4*t)/t**2
    c = (1-e4)**2
    d = 4*S*(1-e4)-4*S*(2+(6*t+4)/t**2)
    e = 4*A*(11+4*t+6/t-e4)
    m,n = d-c*p,e-c*q
    cut = n*n-p*n*m+q*m*m
    [(F,multiplicity)] = sp.factor_list(cut.numer.as_expr())[1]
    assert multiplicity==1
    return F

def hyperelliptic():
    from double_piezas_genus2 import adjoints,u,z
    from math import lcm
    f=fifth_plane();par=Pari();par.default('nbthreads',1);par.allocatemem(128<<20,512<<20,silent=True)
    k,r=map(par,('k','r'));F=par(str(f).replace('**','^')).subst('t',r).subst('B',k)
    hs=adjoints(par,F,r,k,2);common=sp.gcd(*hs);hs=[sp.cancel(a/common) for a in hs];print('common',common,flush=True)
    ctx=fmpz_mpoly_ctx.get(('z','u','s'));Z,U,S=ctx.gens()
    def poly(s):return fmpz_mpoly(str(s).replace('**','^'),ctx)
    N=lcm(*(int(c.q) for h in hs for c in sp.Poly(h,u,z).coeffs())); h,d=[poly(sp.expand(N*a)) for a in hs];g=poly(f.subs({sp.Symbol('B'):z,sp.Symbol('t'):u}));res=g.resultant(h-S*d,'z');factors=[a for a,e in res.factor()[1] if a.degrees()[1] and a.degrees()[2]];assert len(factors)==1;t=factors[0];print('res degrees',t.degrees(),flush=True);assert t.degrees()[1]==2
    dis=t.discriminant('u');co,fac=dis.factor();base=ctx.constant(co)
    for a,e in fac:
        if e%2:base*=a
    print('sextic',base,flush=True)
    x=par('x');model=par(str(base)).subst('s',x);print('reduced',par.hyperellred(model),flush=True);print('disc',par.factor(model.poldisc()),'rational',par.hyperellratpoints(model,300),flush=True)
    return t,base,hs

def rank_bound():
    par=Pari();par.default('nbthreads',1);x=par('x')
    g=-19904*x**6+19328*x**5-2272*x**4-1072*x**3+308*x**2-28*x+1
    assert int(par.polgalois(g)[0])==720
    xs=[par(z) for z in ('0','1/2','-1/4','3/4','1/5','1/6','5/7','1/8','1/14','1/20')]
    assert all(g.subst(x,z).issquare() for z in xs)
    bits=[]
    for p,h in [(11,x*x+1),(19,x*x+11*x+13)]:
        f=h*par.Mod(1,p)
        assert not (g*par.Mod(1,p))%f and par.polisirreducible(f) and int(g.poldisc())%p
        vals=[f.subst(x,z) for z in xs];assert all(vals)
        bits.append(sum((not (v/vals[0]).issquare())<<i for i,v in enumerate(vals[1:])))
    assert bits==[226,460]
    chi=par.hyperellcharpoly(g*par.Mod(1,19));assert chi.polisirreducible()
    print('simple genus-two quotient, two fake Kummer characters',bits,'Galois group S6, rank at least three',flush=True)
    return g
if __name__=='__main__':
    g=rank_bound();_,h,_=hyperelliptic();assert Pari()(str(h)).subst('s','x')==9*g
