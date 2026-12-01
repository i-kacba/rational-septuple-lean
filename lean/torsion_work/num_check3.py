import sys; sys.path.insert(0,'lean/torsion_work')
from num_check import *
from itertools import combinations
fails.clear(); random.seed(11)
a2=lambda a,b,c:a*b+a*c+b*c
a4=lambda a,b,c:a*b*c*(a+b+c)
def tuple_ok(L,n):
    return len(set(L))==n and all(x!=0 for x in L) and all(isq(x*y+1) for x,y in combinations(L,2))
# RegularFamily Tuple 4
for it in range(200):
    w=rnd()
    if w==0: continue
    a=(2/w-w)/2; s=(2/w+w)/2
    if a==0: continue
    b=(a-1/a+s)/2; c=(a-1/a-s)/2
    L=[a,-1/a,b,c]
    if len(set(L))<4 or 0 in L: continue
    chk('RegularFamilyTuple4', tuple_ok(L,4))
# EllipticChange: base s k, c,d with d^2=c(2c+(1+c^2)k)
cnt=0
for it in range(4000):
    m=rnd()
    if m in (0,1,-1): continue
    s,k=sm(m),km(m)
    if s==0 or k==0: continue
    c=rnd()
    if c in (0,1,-1): continue
    val=c*(2*c+(1+c**2)*k)
    if not isq(val) or val==0: continue
    d=F(math.isqrt(val.numerator),math.isqrt(val.denominator))
    D=4*c*(2*c+(1+c**2)*k); aa=(c**2-1)**2; L=aa*k**2/D
    W=(1+c*k,k*d); A,B,C=F(-1),-s**2,s**2
    W2=addE(A,B,W,W)
    ok=D!=0 and onE(A,B,C,W) and W2 is not None and W2[0]==1+L and (L**2+k**2*(1-2*L))*D**2==k**2*(D**2-2*aa*k**2*D+aa**2*k**2) and (L**2+6*L+k**2)*D**2==k**2*(D**2+6*aa*D+aa**2*k**2)
    chk('EllipticChange',ok); cnt+=1
print('EllipticChange instances',cnt)
# FourDivisible: onE, 2R
for it in range(200):
    r,t=abs(rnd()),abs(rnd())
    if r==t or r==0 or t==0: continue
    A,B=r**2+t**2,r**2*t**2
    R=(r*t,r*t*(r+t))
    chk('FourDivisible_onE_2R', onE(A,B,F(0),R) and mulE(A,B,R,2)==(F(0),F(0)))
# OrderEightFamily: a>0, a!=1, 1+a^2 square: a=(1-q^2)/(2q)
for it in range(200):
    q=abs(rnd())
    if q==0 or q==1: continue
    a=(1-q**2)/(2*q)
    if a<=0 or a==1: continue
    c=a-1/a; t=c**2; R=(F(2),a+1/a); A,B,C=t-1,-2*t,t
    ok=onE(A,B,C,R) and mulE(A,B,R,2)==(F(1),F(0))
    chk('OrderEight_onE_2R',ok)
# FourCycle: identity part, points from multiples of some point
for it in range(300):
    a=rnd()
    if a==0: continue
    c=a-1/a; t=c**2; r=a+1/a
    if c==0: continue
    A,B,C=t-1,-2*t,t
    # find points: R=(2,r) on curve? check
    base=(F(2),r)
    if not onE(A,B,C,base): fails['FourCycle_base_not_on_curve']=fails.get('FourCycle_base_not_on_curve',0)+1; continue
    for n in (1,2,3,5):
        P=mulE(A,B,(F(1),F(0)) if False else base,n)
        P=addE(A,B,P,(F(1),F(0))) if P is not None else None
        if P is None or P[0]==2: continue
        u,y=P
        Pp=addE(A,B,P,(F(2),r)); Pn=addE(A,B,P,(F(2),-r))
        if Pp is None or Pn is None: continue
        fn=4*u**4+8*t*u**3+(5*t**2-4*t)*u**2-8*t**2*u+4*t**2
        chk('FourCycle', t**2*(u-2)**2*(1+u*Pp[0]/t)*(1+u*Pn[0]/t)==fn)
# Paper75Norm: points on y^2=x^3+A x^2+x, A=z+1/z
for it in range(300):
    z=rnd()
    if z==0: continue
    A=z+1/z
    # rational points: (-z,0),(-1/z,0),(0,0); also generate from x with square: try small x
    pts=[]
    for xx in [F(n,d) for n in range(-12,13) for d in range(1,7)]:
        val=curve(A,F(1),F(0),xx)
        if isq(val): pts.append((xx,F(math.isqrt(val.numerator),math.isqrt(val.denominator))))
    for (x,y),(u,v) in combinations(pts,2):
        if x==u: continue
        d=x-u; hP=((y-v)/d)**2-A-x-u; hN=((y+v)/d)**2-A-x-u
        J=2*(u*x**2+u**2*x+2*A*u*x+x+u); M=(u*x-1)**2
        ok=d**2*hP*hN==M and d**2*(hP+hN)==J and d**2*(hP+z*x)*(hN+z*x)==M+z*x*J+z**2*x**2*d**2 and d**2*(hP+z**3)*(hN+z**3)==M+z**3*J+z**6*d**2 and d**2*(z+x*hP)*(z+x*hN)==x**2*M+z*x*J+z**2*d**2
        chk('Paper75Norm',ok)
        break
# PublishedWitnesses
W1=[F(4820,6713),F(-6713,4820),F(-12404587884,9588301885),F(3431235,6471332),F(283285860,1002165649),F(-9747036,8089165)]
W2=[F(8,15),F(-15,8),F(-161,120),F(18810,38809),F(-75240,54289)]
W3=[F(24,7),F(-1,7),F(7),F(-237336,4139527),F(161616,37249)]
print('PublishedWitnesses', tuple_ok(W1,6), tuple_ok(W2,5), tuple_ok(W3,5))
print('pass3 fails:',fails)
