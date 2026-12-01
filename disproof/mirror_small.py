"""Good-prime simplicity tests on the newly identified small-genus components."""
from mirror_planes import Pari, Path, json, sp, paired_quotient
from mirror_scan import toric_factors
from cartier_factors import certify_integral, subset_sums
import sys

def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    cfg=[('560,601,603',1,3),('560,601,604',1,3),('560,601,614',3,5),('560,601,614',4,5),('560,601,615',3,5),('560,601,615',4,5),('560,603,610',3,3),('560,604,610',3,3),('560,610,614',1,3)]
    for key,i,g in cfg:
        h=json.loads((Path(sys.argv[1])/(key+'.json')).read_text())[i-1][0];F=p(h.replace('**','^'));u,y=p('u'),p('y');allowed=set(range(1,g));good=[]
        for prime in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            if not certify_integral(p,F,u,y,prime):continue
            ds=toric_factors(p,F,u,y,prime)
            if sum(ds)!=g:continue
            constrained=allowed&subset_sums(ds)
            if constrained!=allowed:good.append((prime,ds));allowed=constrained
            if not allowed:break
        print(key,i,g,good,sorted(allowed),flush=True)

if __name__=='__main__':main()
