from cypari2 import Pari
import sys
p=Pari(128*1024**2);x=p('x'); q=(2*x*x-1)/(x*(x*x-2)); m=-(2*x*x-3*x+2)*(2*x*x+3*x+2)/((x*x-2)*(2*x*x-1));

def sqroot(f):
 # factor the reduced rational function via its numerator times denominator
 p('bcrt_tmp=0'); is_square=p(f'issquare({f},&bcrt_tmp)');
 assert is_square, str(f)[:300]
 return p('bcrt_tmp')

def test(q,m):
 z=q*q;E=p.ellinit([0,z+1/z,0,1,0]);ref=[1,q+1/q];T=[0,0];P=[m*m,m*sqroot((m*m+z)*(m*m+1/z))]
 G=p.ellsub(E,P,ref) # coset generator, already doubled. ref+G=P.
 lim=int(sys.argv[1]);points=[]
 for n in range(1,lim+1):
    for i in range(4):
        W=p.elladd(E,p.ellmul(E,G,n),p.ellmul(E,ref,2*i+1));xx=W[0]
        if any(pt[0]==xx for pt in points):continue
        points.append((xx,n,i));
 for xx,n,i in points:
    for ww,k,j in points:
        if max(k,n)>lim or k<n or xx==ww or xx*ww==1:continue
        F=(1+z)*(ww+z*xx);A=p.numerator(F)*p.denominator(F);fac=p.factor(A);f=p(1)
        for h,e in zip(fac[0],fac[1]):
            if int(e)%2:f*=h
        d=int(p.poldegree(f));print('P Q',n,i,k,j,'degree',d,'genus',max(0,(d-1)//2),flush=True)
        if d<=8:print('LITTLE',p.content(A),f,flush=True)
if __name__=='__main__':test(q,m)
