# Generate closed forms (in f) and square witnesses for RotatedFive.
from sympy import *
f,g=symbols('f g')
s=2*f/(1+f**2); k=(1-f**2)/(1+f**2)
h=s/k
a=(s-1)*(s**2-4*s-4)/(k*(s-2)**2)
b=(s+1)*(s**2+4*s-4)/(k*(s+2)**2)
r=4*s/(4-s**2)
v=(s*(1+r**2)-2*r)/k
m=h*a*b*v
z=2*((h+a+b+v)*(1+m)+2*(h*a*(b+v)+b*v*(h+a)))/(1-m)**2
F=lambda e: factor(cancel(e))
L=lambda e: str(F(e)).replace('**','^')
out={}
for nm,e in [('s2',s-2),('s2p',s+2),('4s',4-s**2),('h',h),('a',a),('b',b),('r',r),('v',v),('m',m),('1m',1-m),('z',z)]:
    out[nm]=L(e)
def root(e):
    e=F(e); n,d=fraction(e)
    c,fl=factor_list(n)
    cd,fld=factor_list(d)
    rt=Integer(1); extra=Integer(1)
    for p,ex in fl:
        rt*=p**(ex//2)
        if ex%2: extra*=p
    for p,ex in fld:
        assert ex%2==0, (p,ex)
        rt/=p**(ex//2)
    c=Rational(c,cd)
    if extra==1:
        sc=sqrt(c); assert sc.is_rational, c
        return ('', F(sc*rt))
    assert extra==1+f**2 or extra==f**2+1, extra
    sc=sqrt(c); assert sc.is_rational
    return ('g', F(sc*rt))
pairs=[('v2',1+v**2),('vh',1+v*h),('va',1+v*a),('vb',1+v*b),('vz',1+v*z),('ha',1+h*a),('hb',1+h*b),('hz',1+h*z),('ab',1+a*b),('az',1+a*z),('bz',1+b*z)]
for nm,e in pairs:
    kind,W=root(e)
    out['W_'+nm]=(kind,str(W).replace('**','^'))
import json
json.dump(out,open('rot5_forms.json','w'),indent=1)
for kk,vv in out.items(): print(kk, (vv if isinstance(vv,str) else vv[0]+' '+vv[1])[:300])
# collect all irreducible denominator factors
facs=set()
for kk,vv in out.items():
    e=sympify((vv if isinstance(vv,str) else vv[1]).replace('^','**'),locals={'f':f})
    n,d=fraction(F(e))
    for p,ex in factor_list(d)[1]: facs.add(str(p).replace('**','^'))
print('DEN FACTORS', facs)
