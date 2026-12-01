"""Exceptional fibres above the five generically colliding genus-three components."""
from mirror_planes import Pari, ROOT, json, anchored, factors_for

ROWS = [('560,601,603','y^2'), ('560,601,604','x*(1+2*y-y^2-x)/y^2'),
        ('560,601,607','x*(1+2*y-y^2-x)/y^2'), ('560,601,608','y^2'), ('560,610,614','x')]


def check(key, collision):
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True)
    x,y,w=p('x'),p('y'),p('w');q=p(collision);n,d=q.numerator(),q.denominator()
    source=json.loads((ROOT/'regconf'/('mirror_'+key.replace(',','_')+'.json')).read_text())
    f,h=map(p,source['remaining']);assert (f.poldegree(w),h.poldegree(w))==(2,4)
    cache=ROOT/'disproof'/'.mirror-cache'/(key+'.json')
    poly=json.loads(cache.read_text())[0][0] if cache.exists() else str(factors_for(p,tuple(map(int,key.split(','))),anchored(p))[0][0])
    plane=p(poly.replace('**','^').replace('u','x'));assert f.subst(w,q).numerator()%plane==0 and h.subst(w,q).numerator()%plane==0
    a,b=f.polcoef(2,w),f.polcoef(1,w);num=-b*d-a*n;den=a*d
    R=sum(h.polcoef(i,w)*num**i*den**(4-i) for i in range(5))
    rem=p.divrem(R,plane,x)[1];res=plane.polresultant(rem,x);factors=p.factor(res)
    candidates=[-g.polcoef(0,y)/g.polcoef(1,y) for g in factors[0] if g.poldegree(y)==1]
    print(key,'remainder',rem.poldegree(x),rem.poldegree(y),'exceptional rational ordinates',candidates,flush=True)
    print('degrees',[(int(g.poldegree(y)),int(n)) for g,n in zip(*factors)],flush=True)
    for t in candidates:
        if t in (-1,0,1):continue
        common=p.gcd(plane.subst(y,t),rem.subst(y,t));print(t,p.factor(common),flush=True)
    return p,plane,f,h,n,d,rem,factors


if __name__=='__main__':
    for key,q in ROWS:check(key,q)
