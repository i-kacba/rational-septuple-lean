import cypari2
from fractions import Fraction as F
pari=cypari2.Pari(); pari.allocatemem(10**9)
for r in [F(-2),F(-3),F(-4),F(-5),F(3),F(4),F(5),F(6),F(7),F(3,2),F(5,2),F(-1,3),F(1,3),F(2,3),F(21,10)]:
    M=(r+1)*(2*r-1)/(r-1)
    E=pari.ellinit([0,1+M,0,M,0])
    rk=pari.ellrank(E)
    gens=rk[3]
    # saturate & reduce
    if len(gens)>0:
        g=pari.ellsaturation(E,gens,100) if hasattr(pari,'ellsaturation') else gens
        L=pari.ellbil(E,g,g) if False else None
    print(str(r),'M=',M,'rank',rk[0],rk[1],'gens',[ (str(P[0]),) for P in gens])
