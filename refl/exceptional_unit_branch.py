"""Implicit branches at a unit orbit, for row 560,610,613."""
from cypari2 import Pari
from itertools import product
p=Pari();p('default(nbthreads,1)');w=p('w+O(w^15)');P=w*w-1
def unit_root(z):
    a=z-1;v=p(1);out=v
    for i in range(1,15):
        v=v*a*(p(3)/2-i)/i;out+=v
    return out
for f,g in product((1,-1),repeat=2):
    t=0*w;v=0*w
    for i in range(15):
        h=unit_root(1+t*t);u=t*(1+w*w)+2*h*w;U=(t-u)/(1+t*u);V=(t-v)/(1+t*v);q=u*U;r=v*V
        A=v*(1-P*q)-t*(2+P+q)-2*f*h*w*unit_root(1+q);B=U*(1-P*r)-t*(2+P+r)-2*g*h*w*unit_root(1+r)
        # Jacobian in (t,v) at w=0 is ((-1,1),(-1,0)).
        t=t+B;v=v+B-A
    print('signs',f,g,'t',t,'u,U,v,V',*[str(x) for x in [u,U,v,V]],'A B',A,B,flush=True)
    free=[t,u,U,v,V];print('guard',all(s.poldegree()>=0 if s.type()!='t_SER' else s.valuation('w')<15 for s in free) and all((free[i]-free[j]).valuation('w')<15 for i in range(5) for j in range(i)))
