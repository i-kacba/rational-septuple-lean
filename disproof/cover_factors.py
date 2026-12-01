"""Scale-cover Prym factors via a signed physical entry on the census models."""
import sys
from cartier_factors import CURVES, Pari, branch_lengths, certify_integral, large_factors
from double_piezas_sieve import load


def physical_plane(par, curve, index):
    t,w,_,F,recovery,decode,*_ = load(par,curve)
    W=par.Mod(w,F)
    A=par.Mod(recovery.numerator(),F)/par.Mod(recovery.denominator(),F)
    scaled=decode(t,W,A)[index]
    entry_square=A*scaled**2
    y=par.varhigher('physical_coordinate',w)
    eq=par.minpoly(entry_square,y)
    degree=int(eq.poldegree(y))
    assert degree==curve.bidegree[1]
    denominator=par(1)
    for j in range(degree):
        denominator=par.lcm(denominator,eq.polcoef(j,y).denominator())
    eq=(eq*denominator).simplify()
    assert eq.poldegree(t) > 0
    assert sum(eq.polcoef(j,y)*entry_square**j for j in range(degree+1))==0
    return eq.subst(y,y*y),t,y


def certificate(par,curve,index,primes):
    f,x,y=physical_plane(par,curve,index)
    g,b=curve.full_genus,curve.quotient_genus
    dims=set(range(1,g-b))
    print('physical',curve.name,'coordinate',index,'bidegree',f.poldegree(x),f.poldegree(y),flush=True)
    for p in primes:
        if not certify_integral(par,f,x,y,p):continue
        lengths=branch_lengths(par,f,x,y,p)
        minus=large_factors(par,f,y,x,p,1,lengths)
        neg=[d for d,m,_ in minus for _ in range(m)]
        assert sum(neg)<=g-b
        if sum(neg)!=g-b:continue
        allowed={0}
        for d in neg:allowed|={i+d for i in allowed}
        if not dims-allowed:continue
        plus=large_factors(par,f,y,x,p,0,lengths)
        pos=[d for d,m,_ in plus for _ in range(m)]
        assert sum(pos)<=b
        if sum(pos)!=b:continue
        dims &= allowed
        print('certificate',curve.name,p,'minus',neg,'plus',pos,'remaining',sorted(dims),flush=True)
        if not dims:break
    return dims


MODELS={
    'closure_H27_568_5x5':(0,[17,97]),
    'closure_H27_568_6x5':(3,[41]),
    'closure_shared_562_18x5':(4,[101]),
    'closure_H27_562_5x8':(0,[47]),
    'closure_shared_598_18x7':(4,[47,59]),
    'closure_H27_598_9x9':(3,[53]),
}


if __name__=='__main__':
    par=Pari();par.allocatemem(192*1024**2,720*1024**2,silent=True);par.default('nbthreads',1)
    for name in sys.argv[1:] or MODELS:
        c=next(c for c in CURVES if c.name==name)
        assert not certificate(par,c,*MODELS[name])
        print('simple complementary factor',name,flush=True)
