import cypari2
from fractions import Fraction as F
pari=cypari2.Pari(); pari.allocatemem(10**9)
res=[]
seen=set()
for num in range(-12,13):
    for den in range(1,9):
        r=F(num,den)
        if r in seen or r in (0,1,F(1,2),-1): continue
        seen.add(r)
        M=(r+1)*(2*r-1)/(r-1)
        E=pari.ellinit([0,1+M,0,M,0])  # Y^2=Z(Z+1)(Z+M) = Z^3+(1+M)Z^2+MZ
        rk=pari.ellrank(E)
        res.append((r,int(rk[0]),int(rk[1])))
zero=[x for x in res if x[1]==0 and x[2]==0]
print('tested',len(res),'rank exactly 0 at',len(zero),[str(x[0]) for x in zero][:30])
print('rank bounds sample',[(str(r),a,b) for r,a,b in res[:40]])
