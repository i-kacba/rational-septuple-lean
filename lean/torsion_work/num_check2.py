import sys; sys.path.insert(0,'lean/torsion_work')
from num_check import *
fails.clear()
random.seed(7)
a2=lambda a,b,c:a*b+a*c+b*c
a4=lambda a,b,c:a*b*c*(a+b+c)
companion=lambda a,c,d:(a-1/a-c-d)/(1+c*d)
label=lambda a,t:(a**2-t**2)/(a*(1+t**2))
for it in range(300):
    # RationalChange
    t=rnd()
    if t!=0:
        m=(t+5/t)/2; w=(t-5/t)/2; s=sm(m)
        x=(m**2-1)*(m**2+4)/(1+m**2)**2; y=w*(m**2-1)*(m**2-4)/(1+m**2)**3
        chk('RationalChange', w**2==m**2-5 and onE(F(-1),-s**2,s**2,(x,y)) and (1+m**2)**2*(x-1)==m**2-5 and (1+m**2)**2*(x-s)==(m**2-1)*(m+2)**2 and (1+m**2)**2*(x+s)==(m**2-1)*(m-2)**2)
    # ConjugateIdentity: need point (h,y) on E_s with h != 0: use multiples of P0
    m=rnd()
    if m in (0,1,-1): continue
    s,k=sm(m),km(m)
    if s==0 or k==0: continue
    A,B,C=F(-1),-s**2,s**2
    for n in range(1,5):
        Q=mulE(A,B,(F(0),s),n)
        if Q is None or Q[0]==0: continue
        h,y=Q
        cx=lambda yy: ((yy-s)/h)**2+1-h
        u,v=cx(y),cx(-y); L=h-1
        chk('ConjugateIdentity', u+v==2*s**2*(2-h)/h**2 and u*v==s**2*(s**2+4-4*h)/h**2 and h**2*ra(s**2,u,v)==L**2+k**2*(1-2*L) and h**2*rb(s**2,u,v)==L**2+6*L+k**2)
    # CompanionIdentities / LabelIdentities
    a,c,d=rnd(),rnd(),rnd()
    if a!=0 and 1+c*d!=0:
        q=-1/a; e=companion(a,c,d)
        ok=(1+d*e==(1+a*d)*(1+q*d)/(1+c*d)) and (1+d*(a+q-d)==(1+a*d)*(1+q*d))
        if 1+c*e!=0: ok=ok and companion(a,c,e)==d
        chk('CompanionIdentities',ok)
    a,t,u=rnd(),rnd(),rnd()
    if a!=0 and t!=0 and u!=0:
        c=label(a,t); d=label(a,u)
        ok=label(a,1/u)==a-1/a-d
        if 1+c*d!=0: ok=ok and companion(a,c,d)==label(a,a/(t*u))
        chk('LabelIdentities',ok)
    # ComplementaryQuotient: need y^2=(d-Kz^2)(e-Kz^2)(f-Kz^2): pick K,z,d,e then solve f s.t. product square: choose y then f
    K,d,e,z,y=rnd(),rnd(),rnd(),rnd(),rnd()
    g=(d-K*z**2)*(e-K*z**2)
    if K!=0 and d!=0 and e!=0 and z!=0 and g!=0:
        f=y**2/g+K*z**2
        if f!=0:
            H=d*e*f; V=H/z**2
            chk('ComplementaryQuotient',(H*y/z**3)**2==(V-K*H/d)*(V-K*H/e)*(V-K*H/f))
    # Paper75Elliptic: y1^2=D(1+zp^2), y2^2=D(p^2+z): identity holds for any y1,y2 satisfying; test with squares by construction impossible generally; test symbolic instead below
    # RankZeroMaps: algebraic
    kk=rnd()
    for (cond,lhs,rhs) in []: pass
print('pass2 fails:',fails)
# RegularFamily
fails.clear()
for it in range(200):
    w=rnd()
    if w==0: continue
    a=(2/w-w)/2; s=(2/w+w)/2
    if a==0: continue
    b=(a-1/a+s)/2; c=(a-1/a-s)/2
    if len({a,-1/a,b,c})<4 or 0 in (b,c): continue
    h=a*b*c; A=a2(a,b,c); B=a4(a,b,c); C=h**2
    P=(F(0),h); S=(F(1),-1/(4*a))
    ok=isq(1+a*b) and isq(1+a*c) and isq(1+b*c) and 1+b*c==1/(4*a**2) and 1+a*b==(a+s)**2/4 and 1+a*c==(a-s)**2/4
    ok=ok and onE(A,B,C,S) and mulE(A,B,S,3) is None and mulE(A,B,P,2)==(F(1),1/(4*a)) and mulE(A,B,P,3)==(-b*c,F(0))
    chk('RegularFamily',ok)
    if not ok and fails['RegularFamily']<3: print('RF detail',a,b,c,mulE(A,B,P,2),mulE(A,B,P,3),mulE(A,B,S,3),onE(A,B,C,S))
print('RegularFamily fails:',fails)
