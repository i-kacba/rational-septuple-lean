from fractions import Fraction as F
from regseven_ref import cosin, signed_seven_check, J, is_sq, signedOut
edges=[tuple(map(int,l.split())) for l in open('edges_2000.txt')]
for p,q,r,s in edges:
    a,al=cosin(F(p,q)); b,be=cosin(F(r,s))
    for trip in ((0,a,b),(a,b,0),(a,0,b)):
        for P,T,g,sept in signed_seven_check(*trip):
            print((p,q,r,s),'triple with 0:',[str(x) for x in trip][:0],'guards',g,'sept',sept, 'J sq',is_sq(J(*trip)), [str(x) for x in T] if T else None)
            break
        break
    break
