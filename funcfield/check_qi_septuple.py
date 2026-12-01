"""Exact check of rStation paper 21's claimed Diophantine septuple over Q(i):
   i*{9/10, 25/24, 16/15, 480704/547215, 3296631/3433960, 450450/516961, 1374025/1236696}.
   For x=i*q, y=i*r (q,r rational): xy+1 = 1-qr is rational; it is a square in Q(i) iff 1-qr = +/- (rational square)."""
from fractions import Fraction as Fr
from math import isqrt
qs=[Fr(9,10),Fr(25,24),Fr(16,15),Fr(480704,547215),Fr(3296631,3433960),Fr(450450,516961),Fr(1374025,1236696)]
def issq(r):
    if r<0: return False
    n,d=r.numerator,r.denominator
    return isqrt(n)**2==n and isqrt(d)**2==d
ok=0
for i in range(7):
    for j in range(i+1,7):
        v=1-qs[i]*qs[j]
        s = 'sq' if issq(v) else ('-sq' if issq(-v) else ('zero' if v==0 else 'NO'))
        ok += s!='NO'
        print(i,j,v,s)
print('distinct',len(set(qs))==7,'conditions ok',ok,'/21')
