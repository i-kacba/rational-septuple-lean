import cypari2
from fractions import Fraction as F
pari=cypari2.Pari(); pari.allocatemem(10**9)
r=F(21,10); M=(r+1)*(2*r-1)/(r-1)
E=pari.ellinit([0,1+M,0,M,0])
rk=pari.ellrank(E); gens=rk[3]
from math import isqrt
def rt(q): return F(isqrt(q.numerator),isqrt(q.denominator))
H=pari.ellheightmatrix(E,gens)
def coeffs(P):
    v=pari.matrix(len(gens),1,[pari.ellheight(E,g,P) for g in gens])
    sol=pari.matsolve(H,v)
    return [round(float(sol[i,0]),4) for i in range(len(gens))]
for name,Z in (('U0',F(495,289)),('V0',F(11,25)),('M/U0',M/F(495,289)),('M/V0',M/F(11,25))):
    Y2=Z*(Z+1)*(Z+M); Y=rt(Y2); assert Y*Y==Y2
    P=[pari(str(Z)),pari(str(Y))]
    print(name,Z,'coeffs',coeffs(P), 'Z+1 square?', rt(Z+1)**2==Z+1)
P1=[pari('-16/5'),pari('32/5')]
print('P1 coeffs',coeffs(P1))
