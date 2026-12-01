from g2tools import *
a=Fr(7)
Q=quartic_for(a)
rk,ru,gens,pts=points(Q,2)
print('rank',rk,ru,'gens',gens,'npts',len(pts), 'tors',pari.elltors(Q.E)[1])
mus=set()
for P in pts:
    uv=Q.to_uv(P)
    if uv is None: continue
    u,v=uv
    assert Q.check(u,v)
    if u*u+2*u-1==0: continue
    mu=g(u)
    assert inG2(mu) and inG2(a/mu), mu
    mus.add(abs(mu))
print(sorted(mus,key=lambda q:max(abs(q.numerator),q.denominator))[:12])
