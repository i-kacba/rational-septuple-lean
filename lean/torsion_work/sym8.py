# verify the 21 radicand identities in sqMean normalization, label a (a/t) closed form
from sympy import *
a,u,v=symbols('a u v',positive=True)
lab=lambda t:(a**2-t**2)/(a*(1+t**2))
h=(a-1/a)/2
L=[a,-1/a,h,lab(u),lab(a/u),lab(v),lab(a/v)]
A=(1+a**2)/2; Bu=(1+u**2)/2; Bv=(1+v**2)/2; Cu=(a**2+u**2)/2; Cv=(a**2+v**2)/2; D=(u**2+v**2)/2; M=(a**2+u**2*v**2)/2
rhs={ (0,1):0,(0,2):A,(0,3):A/Bu,(0,4):u**2*A/Cu,(0,5):A/Bv,(0,6):v**2*A/Cv,
 (1,2):A/a**2,(1,3):(u/a)**2*A/Bu,(1,4):A/Cu,(1,5):(v/a)**2*A/Bv,(1,6):A/Cv,
 (2,3):A*Cu/(a**2*Bu),(2,4):A*Bu/Cu,(2,5):A*Cv/(a**2*Bv),(2,6):A*Bv/Cv,
 (3,4):u**2*A/(Cu*Bu),(3,5):A*M/(a**2*Bu*Bv),(3,6):A*D/(Cv*Bu),
 (4,5):A*D/(Cu*Bv),(4,6):A*M/(Cu*Cv),(5,6):v**2*A/(Cv*Bv)}
bad=[k for k,r in rhs.items() if simplify(L[k[0]]*L[k[1]]+1-r)!=0]
print('bad:',bad)
print('label a (a/u) =',factor(lab(a/u)))
