import json
from pathlib import Path
from cypari2 import Pari

P = Pari()
P.allocatemem(128_000_000,1_000_000_000,silent=True)
P('k'); v=P('v'); kk=P('k')
DIR = Path(__file__).resolve().parent
data=json.loads((DIR/'sources/p129_data.json').read_text())
H=sum(P(c)*v**j*kk**i for (j,i),c in data['plane'])
k=P.Mod(kk,H)


def array(coefficients):
    return P.Polrev([P(c) for c in coefficients],v)


def sym(poly, S):
    for x in S:
        poly=[a+x*b for a,b in zip(poly, [0]+poly[:-1])]
    return poly


print('H discriminant', P.factor(P.poldisc(H,kk)),flush=True)
d=sum(array(f['numerator'])/array(f['denominator'])*k**j for j,f in enumerate(data['d_coefficients']))
L=(k+(4*v*v-1)/k)/2
t=(k-(4*v*v-1)/k)/2
D=(t*t-1)/d
b=(d+D+2*L)/(4*v*v)
x=b-L
p=v*v-1
e=b+d+D+2*b*d*D-2*t*(b*L-1)
ss=sym([1,x,p,0,0,0], [b,d,D])
l0,l1=ss[1]-ss[5],1-ss[4]
m0,m1=1+ss[2]+ss[4],ss[1]+ss[3]+ss[5]
A,B,C=l1*l1-4*ss[5]*m1,2*l0*l1-4*m1-4*ss[5]*m0,l0*l0-4*m0
sd=t*(b*L-1)*(d-D)*(-L*L*v*v+2*L*b*v*v-L*b+4*v**4-4*v*v+1)
assert sd*sd==B*B-4*A*C
h=(-B+sd)/(2*A)
ss=sym([1,0,0,0,0], [b,h,D,e])
A=(1-ss[4])**2
B=2*(1-ss[4])*ss[1]-4*(ss[1]+ss[3])
C=ss[1]**2-4*(1+ss[2]+ss[4])
a=(A*p-C)/(A*x+B)
c=x-a
assert a*a-x*a+p==0
print('decoded',flush=True)

def export(f):
    f=f.lift()
    ds=[f.polcoef(i,kk).denominator() for i in range(5)]
    dn=P.lcm(ds)
    return (f*dn,dn)

table={}
for name,F in (('alpha',1+a*b),('beta',1+e*c)):
    num,den=export(F)
    N=F.norm()
    print(name,'denominator',P.factor(den),flush=True)
    print(name,'norm numerator factors',P.factor(N.numerator()),flush=True)
    print(name,'norm denominator factors',P.factor(N.denominator()),flush=True)
    table[name]=dict(num=str(num),den=str(den),norm=str(N))
(DIR/'p129_radicals.json').write_text(json.dumps(table,indent=2)+'\n')
