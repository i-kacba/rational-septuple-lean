"""On the fixed-ac slice component (r varies), test that ab+1=1+V and bd+1=1+M/U are squares at F_p points."""
import random
from pari_closure import gp
p=1000003
gp(f'F=read("slice_U_factor.gp")*Mod(1,{p});')
U0='495/289'
random.seed(2)
cnt=[0,0,0,0]; n=0
for _ in range(1500):
    rr=random.randrange(2,p-1)
    g=gp(f'lift(subst(F,r,Mod({rr},{p})))')
    if g==0: continue
    for aa in gp(f'polrootsmod({g},{p})'):
        aa=int(gp(f'lift({aa})'))
        q=gp(f'Mod((2*{rr}-1),{p})/Mod({rr}-1,{p})^2'); M=gp(f'Mod({rr}^2-1,{p})*{q}')
        V=gp(f'Mod({aa},{p})^2*{q}/Mod({U0},{p})')
        s1=int(gp(f'kronecker(lift(1+{V}),{p})')); s2=int(gp(f'kronecker(lift(1+{M}/Mod({U0},{p})),{p})'))
        s3=int(gp(f'kronecker(lift(1+{M}/{V}),{p})'))
        n+=1; cnt[0]+=(s1==1); cnt[1]+=(s2==1); cnt[2]+=(s3==1)
print('points',n,'1+V square',cnt[0],'1+M/U square',cnt[1],'1+M/V square',cnt[2])
