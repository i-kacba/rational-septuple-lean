"""Good ordinary reductions obstruct small abelian factors of individual plane components."""
from mirror_planes import Pari, ROOT, json, Path
from mirror_scan import toric_factors,integral
from cartier_factors import subset_sums
from cypari2 import PariError
import sys

def run(cache, genera):
    par=Pari();par.allocatemem(128<<20,512<<20,silent=True);par.default('nbthreads',1)
    seen={};u,y=par('u'),par('y')
    for key,i,var,deg,m,g in genera:
        if var!='u' or not isinstance(g,int) or g<3 or m!=1:continue
        file=cache/(key+'.json');h=json.loads(file.read_text())[i-1][0];F=par(h.replace('**','^'));g0=tuple([str(F)])
        if g0 in seen:print(key,i,g,'same',seen[g0],flush=True);continue
        seen[g0]=[key,i];possible=set(range(1,g));good=[]
        if key == '560,589,610':
            from mirror_compact_geometry import small_model
            reduced = small_model(par, F, ['u','y'])
            par.allocatemem(128<<20,2048<<20,silent=True)
            for q, model, expected in ((43,F,[5,10,13,31]),(127,reduced,[16,43])):
                assert integral(par,model,u,y,q) or integral(par,model,y,u,q)
                degrees = toric_factors(par,model,u,y,q)
                assert sorted(degrees) == expected and sum(degrees) == g
                possible &= subset_sums(degrees)
                good.append((q,degrees))
            assert not possible
            print(key,i,g,good,sorted(possible),flush=True)
            continue
        for prime in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            if not (integral(par,F,u,y,prime) or integral(par,F,y,u,prime)):continue
            if prime>61 and int(deg[0])*int(deg[1])*(prime-1)**2>7000000:continue
            try:
                ds=toric_factors(par,F,u,y,prime)
            except PariError as exc:
                if "stack overflows" not in str(exc):raise
                continue
            if sum(ds)!=g:continue
            new=possible&subset_sums(ds)
            if new!=possible:good.append((prime,ds));possible=new
            if not possible or (key in ('560,569,576','560,610,613') and not ({1,2}&possible)):break
        print(key,i,g,good,sorted(possible),flush=True)

if __name__=='__main__':
    run(Path(sys.argv[1]),[json.loads(s) for path in sys.argv[2:] for s in Path(path).read_text().splitlines()])
