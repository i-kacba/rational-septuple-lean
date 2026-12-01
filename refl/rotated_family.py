"""Square conditions on the nonzero-axis rotated family, parameterized by sine s."""
from mw_search import p,Q,certify,sq,sqrtq,emit
x=p('x');ks=1-x*x;R=4*x/(4-x*x);P=R*R-1;V=x*(1+R*R)-2*R;M=x*V*P/ks;KS1=x+V+x*(1-P);KS3=x*x*V*(1-P)/ks+(x+V)*P;Z=2*(KS1*(1+M)+2*KS3)/(1-M)**2;
def mate(y):return (x-y)*ks/(ks+x*y)
def rad(y,z):return 1+y*z/ks
checks={'v-iv':rad(V,mate(V)),'z-iz':rad(Z,mate(Z)),'v-iz':rad(V,mate(Z))};
def odd_poly(q):
  n=q.numerator()*q.denominator();fac=p.factor(n);h=p(1);
  for g,k in zip(fac[0],fac[1]):
    if int(k)%2:h*=g
  h*=n.pollead()/h.pollead();return h*h.denominator()**2
if __name__=='__main__':
    for name,func in checks.items():
        # k^2=1-s^2 is itself a known square on these inputs.
        cp=min([odd_poly(func),odd_poly(func*ks)],key=lambda h:int(h.poldegree()));H=100000 if cp.poldegree()<=16 else 5000; pts=p.hyperellratpoints(cp,H); vals=set()
        for point in pts:
            sx=Q(str(point[0]));
            if 0<sx<1 and sq(1-sx) and sq(1+sx):vals.add(sx)
        emit('residual',name=name,degree=int(cp.poldegree()),points=len(pts),bound=H,sines=list(vals))
