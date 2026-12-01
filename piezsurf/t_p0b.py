from model import *
a,b,c,d,e,f=F(363,680),F(136,165),F(600,187),F(1054,165),F(-319,2040),F(8325,1496)
L=dict(a=a,b=b,c=c,d=d,e=e,f=f)
from itertools import combinations
for comb in combinations('abcdef',4):
    v=[L[k] for k in comb]; m=prod(v)
    for (i,j),(k,l) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        lhs=(m-3)**2; rhs=4*(v[i]*v[j]+v[k]*v[l]+3)
        if lhs==rhs: print('Piezas',''.join(comb),comb[i]+comb[j],'|',comb[k]+comb[l])
# G4 values
def G4(q):
    m=prod(q); return m*m-6*m-3+esym(q,1)**2-4*esym(q,2)
for comb in combinations('abcdef',4):
    v=[L[k] for k in comb]; g=G4(v)
    print(''.join(comb),'G4 square' if is_sq(g) else '', 'G4=0' if g==0 else '')
