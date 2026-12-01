from fractions import Fraction as Fr
from pari_closure import gp
gp("Rtest='R; Atest='A; vr='r; vU='U; va='a;")
r=Fr(21,10); p_=r*r-1; q=(2*r-1)/(r-1)**2; M=p_*q
E=gp(f'ellinit([0,1+{M},0,{M},0])')
rk=gp.ellrank(E); gens=list(rk[3]); print(gens)
P=gp.elladd(E,gp.elladd(E,gens[0],gp.ellneg(E,gens[1])),gens[2])
print('G1-G2+G3 =',P)
for tt in [gp('[0]')]+list(gp.elltors(E)[2]):
    print(' +T',gp.elladd(E,P,tt))
gp(f'rr={r}; Lr=clos(rr,U,a,1); Hr=numerator(nrm(Lr[1]));')
g=gp('subst(Hr,U,495/289)'); print('roots',gp(f'nfroots(,{g})'))
