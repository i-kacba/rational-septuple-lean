import sys; sys.path.insert(0,'..')
from fractions import Fraction as F
from itertools import combinations
from scout_formulas import regular_fifths, R4, R5, check, is_sq
a,b,c,d,e,f=F(363,680),F(136,165),F(600,187),F(1054,165),F(-319,2040),F(8325,1496)
x=F(0)
L=dict(a=a,b=b,c=c,d=d,e=e,f=f,x=x)
names='abcdefx'
print('check sextuple', check([a,b,c,d,e,f]))
for k in (4,5):
    for comb in combinations(names,k):
        if 'x' in comb and k==4: pass
        vals=[L[n] for n in comb]
        if k==4:
            v=R4(*vals)
        else:
            v=R5(*vals)
        if v==0: print('regular',''.join(comb))
# Piezas pairings
for comb in combinations('abcdef',4):
    vals=[L[n] for n in comb]
    m=vals[0]*vals[1]*vals[2]*vals[3]
    for (i,j),(k,l) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        if (m-3)**2==4*(vals[i]*vals[j]+vals[k]*vals[l]+3):
            print('Piezas',''.join(comb),comb[i]+comb[j],'|',comb[k]+comb[l])
