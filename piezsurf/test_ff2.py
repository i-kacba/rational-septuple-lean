from ffmodel import *
from fractions import Fraction as F
import numpy as np
def red(x,p): x=F(x); return x.numerator*pow(x.denominator,-1,p)%p
def full_board(ff,r):
    """(U,a) with only R^2 a square (not individual roots); returns arrays + legendre of 1+U,1+M/U,1+V"""
    p=ff.p
    pp=(r*r-1)%p; s=r*ff.inv[(r-1)%p]%p; q=(2*r-1)*ff.inv[(r-1)*(r-1)%p]%p; M=pp*q%p
    U,A=np.meshgrid(np.arange(1,p,dtype=np.int64),np.arange(1,p,dtype=np.int64),indexing='ij')
    U=U.ravel();A=A.ravel()
    V=A*A%p*q%p*ff.inv[U]%p
    X1=(1+U)%p; X2=(1+M*ff.inv[U])%p; X3=(1+V)%p; X4=(1+M*ff.inv[V])%p
    R2=r*r%p*s%p*s%p*X1%p*X2%p*X3%p*X4%p
    R0=ff.sqrt[R2]
    ok=(V!=0)&(R0>0)
    U,A,V,X1,X2,X3,R0=(z[ok] for z in (U,A,V,X1,X2,X3,R0))
    b=V*ff.inv[A]%p; c=U*ff.inv[A]%p; d=pp*ff.inv[A]%p
    return dict(r=r,M=M,U=U,a=A,V=V,b=b,c=c,d=d,R0=R0,X1=X1,X2=X2,X3=X3)
for p in (101,103,107,109,113):
    ff=FF(p)
    r=red(F(21,10),p)
    B=full_board(ff,r)
    tot=0; split=0
    for sg in (1,-1):
        e,f,x,G,good=closure(ff,B,sg)
        z=(G==0)&good
        tot+=int(z.sum())
        leg=lambda X: (ff.sqrt[X[z]]>=0)
        split+=int((leg(B['X1'])&leg(B['X2'])&leg(B['X3'])).sum())
        print(p,sg,'pts',int(z.sum()),'1+U sq',int(leg(B['X1']).sum()),'1+M/U sq',int(leg(B['X2']).sum()),'1+V sq',int(leg(B['X3']).sum()))
    print('p',p,"S'_r pts",tot,'with all roots',split)
