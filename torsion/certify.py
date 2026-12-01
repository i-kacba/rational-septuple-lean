from quotient import *
from pathlib import Path

def cert(k):
    (a,b,c),K,rr,d,H,E2,E3=setup(k)
    assert len(set(rr))==3 and all(d)
    tors=p.elltors(E3); assert p.ellrank(p.ellminimalmodel(E3),0)[1]==0
    rank=p.ellrank(p.ellminimalmodel(E2),0)[:2]
    zz=set()
    for i in range(int(tors[1][0])):
        for j in range(int(tors[1][1])):
            Q=p.elladd(E3,p.ellmul(E3,tors[2][0],i),p.ellmul(E3,tors[2][1],j));
            if len(Q)>1 and Q[0]:zz.add(H/F(str(Q[0])))
    sq=sorted(v for v in zz if rational_square(v))
    # z=0 produces y^2=d0*d1*d2. Infinity never decodes to an ordinary orbit.
    return (a,b,c),rank,sq,rational_square(H),rational_square(-K),sorted(zz)

if __name__=='__main__':
    import re
    cases=0
    for line in Path(__file__).with_name('quotient_search.log').read_text().splitlines():
        if not re.search(r'\[[1-9], [1-9]\] \[0, 0\]',line):continue
        k=F(line.split()[0]);abc,rank,vals,zero,infty,zz=cert(k); print(k,*abc,'rank',rank,'nonzero finite z^2',vals,'z0',zero,'infty',infty,flush=True)
        if not vals and not zero:cases+=1
    print('excluded finite orbits',cases)
