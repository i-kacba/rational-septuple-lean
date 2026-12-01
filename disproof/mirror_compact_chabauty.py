"""Chabauty at 7 for the rank-one compact mirror genus-two factor."""
from cypari2 import Pari
from prym596_mw import Jacobian


class MirrorJacobian(Jacobian):
    def __init__(self, prime=None):
        self.par = par = Pari()
        self.p = prime
        self.x = x = par('x')
        self.g = -(x*x-2*x-1)*(2*x**4-x*x+2*x-1)
        z = par('z')
        self.e = e = par.Mod(z, z*z-2*z-1) if prime is None else par.Mod(4, prime)
        assert not self.g.subst(x,e)
        self.zero = (x**0*e**0, 0*x)
        self.F = sum(self.g.polcoef(i)*x**(6-i)*(e*x+1)**i for i in range(7))
        def point(a,b):
            t=1/(a-e)
            return x-t,b*t**3
        P,Q=point(1,2),point(-1,2)
        self.G=self.add(P,(Q[0],-Q[1]))
        self.base=self.add(P,Q)


def residue(par,a,e,q):
    f=par.lift(a)
    h=f.subst('z',e)
    assert h.denominator()%7
    return int(h.numerator())*pow(int(h.denominator()),-1,q)%q


def main():
    j=MirrorJacobian(7)
    n=j.order()
    J=MirrorJacobian()
    par=J.par
    m=7**4
    e=next(i for i in range(4,m,7) if (i*i-2*i-1)%m==0)
    # A translated, non-theta, smooth Mumford chart at P+Q.
    U,V=J.add(J.base,J.mul(J.G,n))
    coeff=[residue(par,U.polcoef(i),e,m) for i in range(3)]
    def evaluate(a):
        t=pow(a-e,-1,m)
        return sum(c*t**i for i,c in enumerate(coeff))%m
    lifts=[next(t for t in range(a,m,7) if not evaluate(t)) for a in (1,-1)]
    # At both starting points the ordinate is +2. Check both signs and
    # square-free special fibre before using x as the integration variable.
    for a in (1,-1):
        t=pow(a-e,-1,7)
        assert sum(residue(par,V.polcoef(i),e,7)*t**i for i in range(2))%7==2*t**3%7
    assert lifts[0]%7!=lifts[1]%7
    h,k=lifts[0]-1,lifts[1]+1
    val=min(int(par.valuation(t,7)) for t in (h,k) if t)
    assert 0<val<4
    log0=(h+k)//7**val%7
    log1=(h-k)//7**val%7
    print('order',n,'translated abscissae mod',m,lifts,'normalized log vector up to scalar',(log0,log1))
    zeros=[a for a in range(7) if (log1-a*log0)%7==0]
    print('zero abscissae of the annihilator mod 7',zeros)
    print('smooth projective residue disks',[(s,t) for s in range(7) for t in range(7) if not (J.g.subst(J.x,s)-t*t)%7])
    assert not par.Mod(-2,7).issquare()

if __name__=='__main__':main()
