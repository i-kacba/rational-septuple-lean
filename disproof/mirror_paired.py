"""Ramification and Frobenius on the paired-R4 quotient of the two 580 rows."""
from mirror_planes import ROOT, json, Pari
from mirror_genus import Projection
from mirror_compact_geometry import small_model
from mirror_scan import integral, toric_factors
from cartier_factors import subset_sums

def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    for coeffs,expected in [([0,9,0,-16,64],7),([0,1,0,-1,0],6)]:
        E=p.ellinit(coeffs); rank=E.ellrank(); order,_,generators=E.elltors()
        assert list(rank[:2])==[0,0] and order==expected
        print('rank zero',coeffs,'affine abscissae',sorted(set(str(E.ellmul(generators[0],n)[0]) for n in range(1,expected))),flush=True)
    x,v=p('x'),p('v')
    for j in (612,613):
        path=ROOT/'regconf'/f'mirror_580_596_{j}_paired_factors.json'
        for s,m,a,b in json.loads(path.read_text()):
            F=p(s); g=Projection(p,F,x,v).genus();print(j,a,b,g,flush=True)
            if g<2:continue
            F=small_model(p,F,['x','v'])
            allowed=set(range(1,g))
            for q in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
                if not (integral(p,F,x,v,q) or integral(p,F,v,x,q)):continue
                ds=toric_factors(p,F,x,v,q)
                if sum(ds)==g:
                    allowed &= subset_sums(ds);print('good',q,ds,sorted(allowed),flush=True)
                if not allowed:break

if __name__=='__main__':main()
