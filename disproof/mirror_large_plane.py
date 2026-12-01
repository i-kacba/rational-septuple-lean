"""Direct unanchored projection and a simple-branch lower bound on its genus."""
from mirror_planes import Pari, ROOT, json
from mirror_scan import integral
from mirror_compact_frobenius import cyclic
import flint
import sys

def run(key):
    par=Pari();par.allocatemem(128<<20,512<<20,silent=True);par.default('nbthreads',1)
    data=json.loads((ROOT/'regconf'/('mirror_'+key+'.json')).read_text());L,X=map(par,data['projection']);Y=par(data['middle_variable'])
    a,b=map(par,data['resultant_of']);F=a.polresultant(b,Y)
    for q in (L,1-L,X,X-1,X-L,X**2-L):
        while True:
            div,rem=par.divrem(F,q,q.variable())
            if rem:break
            F=div
    print(key,'plane bidegree',F.poldegree(L),F.poldegree(X),flush=True)
    for k in (2,3,-1,5,7):
        h=F.subst(L,k);ds=[int(q.poldegree()) for q in par.factor(h)[0]];print('fibre',k,ds,flush=True)
        if ds==[int(F.poldegree(X))]:break
    for p in (13,17,19,23,29,31,37):
        G=F*par.Mod(1,p);d=int(G.poldegree(X));disc=G.poldisc(X);deriv=disc.deriv(L);g=par.gcd(disc,deriv);simple=disc/g;simple=(simple/par.gcd(simple,g)).simplify();s=int(simple.poldegree(L))
        # Exclude leading coefficient zeros; each remaining simple root lifts to
        # its own characteristic-zero branch point of the degree-d projection.
        lc=G.polcoef(d,X);s-=int(par.gcd(simple,lc).poldegree(L));absint=integral(par,F,L,X,p) or integral(par,F,X,L,p)
        print('prime',p,'simple branch points',s,'genus lower bound',1-d+(s+1)//2,'geometrically integral',absint,flush=True)
        if absint:
            ctx=flint.nmod_mpoly_ctx.get(tuple(data['projection']),p)
            ds,_=cyclic(par,flint.nmod_mpoly(str(F),ctx),L,X,p)
            print('normalization Frobenius degrees',ds,'generic genus at least',sum(ds),flush=True);break

if __name__=='__main__':
    for key in sys.argv[1:]:run(key)
