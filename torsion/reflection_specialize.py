"""Gusic--Tadic specialization certificate and rational fibre ranks."""
from itertools import combinations
from fractions import Fraction as F
from reflection_surface import p
t=p('t'); u=t*t+5; v=2*t; A=(u*u+v*v)**2; B=4*u*v*(v*v-u*u); roots=(A,B,-B)
factors=[]
for k,e in enumerate(roots):
    disc=(e-roots[(k+1)%3])*(e-roots[(k+2)%3])
    fs=list(p.factor(disc)[0]); factors.append(fs);print('factors',k,fs)
for t0 in range(1,80):
    ok=True
    for fs in factors:
        basis=[p(1)]
        for f in fs:
            a=p.subst(f,t,t0); new=[d*a for d in basis]
            if any(p.issquare(abs(d)) or p.issquare(2*abs(d)) for d in new):ok=False;break
            basis+=new
        if not ok:break
    if not ok:continue
    m=F(t0*t0+5,2*t0); w=F(t0*t0-5,2*t0);s=4*m*(1-m*m)/(1+m*m)**2;z=s*s
    E=p.ellinit([0,-1,0,-z,z]); rank=p.ellrank(E);print('injective at',t0,m,'rank',rank[:2],flush=True)
    if int(rank[1])==2:break
