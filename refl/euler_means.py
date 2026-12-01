"""Test elliptic translations along the explicit sextic family of three square means."""
from itertools import permutations
from mw_search import p,emit
from math import gcd
T=p('x'); a=(T*T+4*T+2)*(T**4-8*T**3-28*T*T-16*T+4);b=(T*T-2)*(T**4+16*T**3+36*T*T+32*T+4);c=(T*T-2)*(7*T**4+32*T**3+60*T*T+64*T+28)
x=T**6+6*T**5+38*T**4+88*T**3+76*T*T+24*T+8;y=5*T**6+22*T**5+30*T**4+24*T**3+60*T*T+88*T+40;z=(T*T-2)*(5*T**4+24*T**3+52*T*T+48*T+20)
assert (a*a+b*b)==2*x*x and a*a+c*c==2*y*y and b*b+c*c==2*z*z
L=[a,b,c];M=[[0,x,y],[x,0,z],[y,z,0]]
def oddpart(q):
    n=q.numerator()*q.denominator(); fac=p.factor(n); odd=p(1)
    for a,b in zip(fac[0],fac[1]):
        if int(b)%2:odd*=a
    coeff=n.pollead()/odd.pollead(); poly=odd*coeff; poly=poly*(poly.denominator()**2);return int(odd.poldegree()),poly
def run(depth,height=0):
    for i in range(3):
        j,k=sorted(set(range(3))-{i});A,B,C=L[i],L[j],L[k];E=p.ellinit([0,B*B+C*C,0,B*B*C*C,0]);P=p([A*A,2*A*M[i][j]*M[i][k]]);Q=p([B*B,2*B*B*M[j][k]]);assert p.ellisoncurve(E,P) and p.ellisoncurve(E,Q);
        for n in range(depth+1):
            for m in range(-depth,depth+1):
                if (n+m)%2!=1 or n+abs(m)<=1 or n+abs(m)>depth or (n==0 and m<0):continue
                R=p.elladd(E,p.ellmul(E,P,n),p.ellmul(E,Q,m)); X=R[0];
                for trans,XX in enumerate([X,(B*C)**2/X]):
                    if XX in [A*A,B*B,C*C]:continue
                    d,K=oddpart((A*A+XX)/2);
                    hits=[]
                    if height and 0<d<=50:
                        for point in p.hyperellratpoints(K,height):
                            t=point[0]
                            if XX.denominator().subst('x',t)==0:continue
                            vals=[abs(v.subst('x',t)) for v in L]; cand=XX.subst('x',t);
                            if cand<=0 or not p.issquare(cand) or any(cand==v*v for v in vals) or any(v==0 for v in vals) or len(set(map(str,vals)))<3:continue
                            fourth=p.sqrtint(cand.numerator())/p.sqrtint(cand.denominator());assert all(p.issquare((v*v+cand)/2) for v in vals);hits.append((str(t),list(map(str,vals+[fourth]))))
                    emit('euler-section',base=i,n=n,m=m,trans=trans,degree=d,genus=(d-1)//2 if d else 0,hits=hits)
if __name__=='__main__':
    import sys
    run(*map(int,sys.argv[1:]))
