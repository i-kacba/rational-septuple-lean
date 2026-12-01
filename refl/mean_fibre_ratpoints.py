"""Height-bounded genus-two check for a fourth length around each integer triangle."""
import sys
from mw_search import p,Q,emit
from means_mw import inG,score
x=p('x');H=int(sys.argv[2]); total=0; points=0; hit=0
for line in open(sys.argv[1]):
    if not line.startswith('T '):continue
    L=list(map(int,line.split()[1:])); found=set()
    for scale in L:
        z=(scale*x)**2;poly=2*(z+L[0]**2)*(z+L[1]**2)*(z+L[2]**2);R=p.hyperellratpoints(poly,H);points+=len(R);total+=1
        for P in R:
            v=abs(Q(str(P[0])))*scale
            if not v or v in L or v in found or not all(inG(v/w) for w in L):continue
            found.add(v);score7,wit=score(list(map(Q,L))+[v]);emit('four',L=L,v=v,score=score7,witness=wit);hit+=1
    emit('triangle',L=L,charts=3,extensions=len(found))
emit('totals',curves=total,points=points,found=hit)
