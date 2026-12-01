# Exact numeric tests of the TorsionSpec statements (torsion/REPORT.md "Lean statements").
# addE/mulE mirror the Lean definitions exactly (Option points, if-branches).
from fractions import Fraction as F
import random, math
random.seed(1)
def isq(q):
    q=F(q)
    if q<0: return False
    n,d=q.numerator,q.denominator
    return math.isqrt(n)**2==n and math.isqrt(d)**2==d
def curve(A,B,C,x): return x**3+A*x**2+B*x+C
def onE(A,B,C,P): return P is None or P[1]**2==curve(A,B,C,P[0])
def addE(A,B,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and y+v==0: return None
    j=(3*x**2+2*A*x+B)/(2*y) if x==u else (v-y)/(u-x)
    h=j**2-A-x-u
    return (h, j*(x-h)-y)
def mulE(A,B,P,n):
    R=None
    for _ in range(n): R=addE(A,B,R,P)
    return R
def rnd(): 
    return F(random.randint(-30,30) or 1, random.randint(1,30))
fails={}
def chk(name,cond):
    if not cond: fails[name]=fails.get(name,0)+1
sm=lambda m: 4*m*(1-m**2)/(1+m**2)**2
km=lambda m: (m**4-6*m**2+1)/(1+m**2)**2
entry=lambda s,k,u:(s**2-u)/(s*k)
refl=lambda t,x:(t-x)/(1+t*x)
ra=lambda z,u,v:1-u-v+u*v/z
rb=lambda z,u,v:1-u*v/z
for it in range(300):
    m=rnd()
    if 1-m**2==0 or m==0: continue
    s,k=sm(m),km(m)
    if s==0 or k==0: continue
    # StrongParam
    f=2*m/(1-m**2)
    chk('StrongParam', s==2*f/(1+f**2) and k==(1-f**2)/(1+f**2) and isq(1+f**2) and s**2+k**2==1 and isq(1+s) and isq(1-s))
    # ReflectionCoordinates
    u,v=rnd(),rnd()
    if u!=1:
        t=s/k; x=entry(s,k,u); w=entry(s,k,v)
        ok=(1+t*x==(1-u)/k**2) and (1+2*t*x-x**2==(1-u**2/s**2)/k**2) and (1+x*w==ra(s**2,u,v)/k**2) and (1+t*(x+w)-x*w==rb(s**2,u,v)/k**2) and (1+t*x!=0) and (refl(t,x)==entry(s,k,(u-s**2)/(u-1)))
        chk('ReflectionCoordinates',ok)
    # SmallMultiples (3P,5P)
    A,B,C=F(-1),-s**2,s**2
    P=(F(0),s); z=s**2
    P3=mulE(A,B,P,3)
    ThreeX=8*z*(4-z)/(z+4)**2
    chk('SmallMultiples3', P3 is not None and P3[0]==ThreeX and ThreeX-1==-(3*z-4)**2/(z+4)**2)
    if z**3+44*z**2-80*z+64!=0:
        P5=mulE(A,B,P,5)
        FiveX=(-24*z**6+608*z**5-768*z**4-9216*z**3+18432*z**2-8192*z)/(z**3+44*z**2-80*z+64)**2
        chk('SmallMultiples5', P5 is not None and P5[0]==FiveX)
    # ReflectionTranslation on a random point of E: pick u with y rational? use multiples of P
    for n in range(1,4):
        Q=mulE(A,B,P,n)
        if Q is None or Q[0]==1: continue
        uu,yy=Q
        R=addE(A,B,Q,(F(1),F(0)))
        chk('ReflectionTranslation', R==((uu-s**2)/(uu-1), -(1-s**2)*yy/(uu-1)**2))
print('pass1 fails:',fails)
