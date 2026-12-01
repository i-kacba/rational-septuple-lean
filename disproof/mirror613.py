"""The hyperelliptic quotient of the (12,20) component of 560,610,613."""
from mirror_planes import Pari, sp, paired_quotient, anchored, factors_for
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from double_piezas_genus2 import adjoints, u, z

def data():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    fs=factors_for(p,(560,610,613),anchored(p));f=next(f for f,e in fs if sp.degree(f,sp.Symbol('u'))==12)
    g=paired_quotient(f).subs({sp.Symbol('y'):u,sp.Symbol('L'):z})
    F=p(str(g).replace('**','^')); U,Z=(next(v for v in F.variables() if str(v)==n) for n in ('u','z'))
    D,E=adjoints(p,F,U,Z)
    n,d=sp.fraction(sp.cancel((E-4*D)/D))
    return p,g,n,d

def main():
    p,g,n,d=data(); k=sp.Symbol('k')
    a=(k*k-2)**2*(k*k+2*k+2);b=8*(k+1)**2*(k*k-2);c=-(k*k+2*k+2)**2*(k*k+6*k+6)
    # Work in PARI for the exact multivariate division.
    to=lambda f:p(str(f).replace('**','^'))
    N,D,G,U=map(to,[n,d,g,u]); H=N**2-2*D**2; J=N**2+2*N*D+2*D**2
    eq=H**2*J*U**2+8*(N+D)**2*H*D**2*U-J**2*(N**2+6*N*D+6*D**2)
    Q=eq/G; assert Q.denominator()==1;print('certificate quotient terms',len(sp.Poly(sp.sympify(str(Q).replace('^','**')),u,z).terms()))
    print('basepoint resultant',sp.factor(sp.gcd(sp.resultant(n,d,z),sp.resultant(g,d,z))))
    print('n',sp.factor(n),'d',sp.factor(d),flush=True)
    print('elliptic',[(E.ellrank(),E.elltors()) for E in [p.ellinit([0,16,0,128,256]),p.ellinit([0,0,0,-64,256])]])
    path=Path(__file__).with_name('.mirror613_cert');path.write_text('\n'.join(map(str,[g,n,d,sp.sympify(str(Q).replace('^','**'))])))

if __name__=='__main__':
    main()
