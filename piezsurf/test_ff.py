from ffmodel import *
from fractions import Fraction as F
import numpy as np
def red(x,p): x=F(x); return x.numerator*pow(x.denominator,-1,p)%p
for p in (101,103,107):
    ff=FF(p)
    r=red(F(21,10),p); U0=red(F(495,289),p); a0=red(F(363,680),p)
    B=board_points(ff,r)
    idx=np.where((B['U']==U0)&(B['a']==a0))[0]
    for sg in (1,-1):
        e,f,x,G,good=closure(ff,B,sg)
        print(p,sg,'x',x[idx],'G',G[idx],'expected e',red(F(-319,2040),p),red(F(8325,1496),p),'got',e[idx],f[idx])
    # count points of S'_r : (U,a,R) with G=0
    tot=0
    for sg in (1,-1):
        e,f,x,G,good=closure(ff,B,sg)
        tot+=int(((G==0)&good).sum())
    print('p',p,'board pts',len(B['U']),'S_r pts (U,a,sign)',tot)
