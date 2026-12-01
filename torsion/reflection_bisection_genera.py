"""Genus of the conjugate orbit pair P0 +/- 2W on each polynomial bisection."""
from reflection_surface import p,squareclass
from pathlib import Path
from itertools import combinations
import sys
m=p('m');s=4*m*(1-m*m)/(1+m*m)**2; k=(m**4-6*m*m+1)/(1+m*m)**2;A=(m*m+1)**2

def cover(qs):
    # Sum of the genera of all nontrivial quadratic character covers.
    factors=[]
    for f in qs:
        factors.append({str(a):int(p.poldegree(a)) for a in p.factor(f)[0]})
    degrees={a:d for fs in factors for a,d in fs.items()}; masks=[frozenset()]
    for fs in factors:masks+= [v.symmetric_difference(fs) for v in masks]
    answer=0
    for mask in set(masks)-{frozenset()}:
        d=sum(degrees[g] for g in mask);answer+=(d-1)//2
    return answer,len(set(masks))

def main(path):
    answers=[]
    for line in Path(path).read_text().splitlines():
        if ' | ' not in line:continue
        _,sq,x=line.split(' | ');d=p(sq);x=p(x);v=x/A-1
        L=(v*v-k*k)**2/(4*v*(v*v+2*v+k*k));ra=squareclass(L*L+k*k*(1-2*L));rb=squareclass(L*L+6*L+k*k)
        if not ra or not rb:print('degenerate',x);continue
        ca=cover([d,ra]);cb=cover([d,rb]);cab=cover([d,ra,rb]);answers.append((cab[0],ca[0],cb[0],cab[1],str(d),str(x)))
    for row in sorted(answers)[:20]:print(*row,sep=' | ')
    print('checked',len(answers),'full degree8',sum(row[3]==8 for row in answers))
if __name__=='__main__':main(sys.argv[1])
