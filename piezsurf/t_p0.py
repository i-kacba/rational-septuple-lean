from model import *
a,b,c,d,e,f=F(363,680),F(136,165),F(600,187),F(1054,165),F(-319,2040),F(8325,1496)
x=F(0)
print('fifth_sum adef',fifth_sum([a,d,e,f]),' bcef',fifth_sum([b,c,e,f]))
print('fifths adef',fifths([a,d,e,f]),'fifths bcef',fifths([b,c,e,f]))
print('fifths abce',fifths([a,b,c,e]),'fifths bdef',fifths([b,d,e,f]))
print('fifths abcd',fifths([a,b,c,d]))
# other regular structures: fourths of triples equal to members
from itertools import combinations
L=dict(a=a,b=b,c=c,d=d,e=e,f=f)
def fourths(t):
    x,y,z=t; r_=rt(x*y+1)*rt(x*z+1)*rt(y*z+1); base=x+y+z+2*x*y*z
    return base+2*r_, base-2*r_
for T in combinations('abcdef',3):
    fo=fourths([L[k] for k in T])
    hits=[k for k in L if L[k] in fo]
    if hits: print('triple',''.join(T),'regular fourth(s) in set:',hits, 'zero fourth' if 0 in fo else '')
    elif 0 in fo: print('triple',''.join(T),'has fourth 0')
# Piezas for every quadruple/pairing incl e,f
