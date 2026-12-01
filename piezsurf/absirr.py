"""Average number of F_p points per fibre of a plane curve factor: ~ (# of F_p-rational geometric components)."""
import sys, random
from pari_closure import gp
fn, t, y, p = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
gp(f'F=read("{fn}")*Mod(1,{p});')
N=int(sys.argv[5]) if len(sys.argv)>5 else 3000
random.seed(1)
tot=0
for _ in range(N):
    tt=random.randrange(p)
    g=gp(f'lift(subst(F,{t},Mod({tt},{p})))')
    if g==0: continue
    tot+=int(gp(f'#polrootsmod({g},{p})'))
print(fn,'avg points per fibre',tot/N)
