"""A Chabauty residue disk bound for each of the two rank-at-most-one Jacobians."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json,sys
from cypari2 import Pari
from four_dkms_quartic_descent import ROW,ROOT,forms,degrees
sys.path.insert(0,str(Path('../disproof').resolve()))
from prym596_mw import Jacobian

class OddJacobian(Jacobian):
    def __init__(self, sign, p=None):
        self.par=par=Pari();self.p=p;self.x=x=par('x')
        self.e=par.Mod(1,p) if p else par(1)
        t=-sign*x;self.F=self.g=self.e*sign*(t+1)*(9-t*t)*(t*t+6*t+1)
        self.zero=(par.Pol([self.e],x),par.Pol([0*self.e],x))
        self.a,self.b=(0,3) if sign==1 else (-5,16)
        self.G=(self.e*(x-self.a),self.e*self.b)
        assert self.F.subst(x,self.a)==self.e*self.b**2

def prime_test(sign, classes, prime):
    Jp=OddJacobian(sign,prime);par=Jp.par
    assert Jp.g.poldisc()
    squares={q*q%prime for q in range(prime)}
    nonsquare=next(q for q in range(1,prime) if q not in squares)
    residues=[]
    for a,b in [(q,1) for q in range(prime)]+[(1,0)]:
        admissible=any(all(f*d*(scalar if deg%2 else 1)%prime in squares
                           for f,d,deg in zip(forms(a,b),ds,degrees))
                       for ds in classes for scalar in (1,nonsquare))
        if admissible:residues.append((a,b))
    if any(not a or (-sign*b*pow(a,-1,prime)-Jp.a)%prime for a,b in residues):return
    assert residues and Jp.b%prime
    order=Jp.order();J=OddJacobian(sign);x=J.x
    step=J.mul(J.G,order);assert step!=J.zero
    branch=next(i for i in (sign,3*sign,-3*sign) if (i-J.a)%prime)
    base=J.add(J.G,(x-branch,0*x))
    U,V=J.add(base,step)
    assert U.poldegree()==2
    for precision in range(2,7):
        m=prime**precision
        def red(v):
            h=Fraction(str(v));return h.numerator*pow(h.denominator,-1,m)%m
        co=[red(U.polcoef(i)) for i in range(3)]
        def hensel(z):
            z%=prime
            for _ in range(precision):z=(z-(co[0]+co[1]*z+co[2]*z*z)*pow(co[1]+2*co[2]*z,-1,m))%m
            return z
        za,zc=hensel(J.a),hensel(branch)
        va=red(V.subst(x,za));vc=red(V.subst(x,zc));assert (va-J.b)%prime==vc%prime==0
        h=(za-J.a)%m;k=vc
        if not (h or k):continue
        e=min(int(par.valuation(i,prime)) for i in (h,k) if i)
        assert 0<e<precision
        h=h//(prime**e)*pow(2*J.b,-1,prime)%prime
        k=k//(prime**e)*pow(int(J.F.deriv().subst(x,branch)),-1,prime)%prime
        log0=(h+k)%prime;log1=(J.a*h+branch*k)%prime
        assert log0 or log1
        if not (log1-J.a*log0)%prime:return
        return dict(prime=prime,admissible_projective_residues=residues,known_point=[J.a,J.b],
                    local_order=order,translation_branch=branch,modulus=m,translated_roots=[za,zc],
                    translated_ordinates=[va,vc],log_valuation=e,log_direction=[log0,log1],
                    annihilator_at_centre=(log1-J.a*log0)%prime)

if __name__=='__main__':
    raw=json.loads((ROOT/ROW/'quartic_descent.json').read_text());cs=raw['open_classes']
    ranks=json.loads((ROOT/ROW/'class_rank.json').read_text())
    assert all(v['rank_upper']==1 and v['selmer_dimension_bound']==4 for v in ranks.values())
    assert all(v.get('status') in ('no rational U','chart guard') or v['trace']==[] for v in raw['fibres'])
    cert={}
    for sign,classes in [(1,[cs[0],cs[2]]),(-1,[cs[1]])]:
        assert all((1 if ds[0]*ds[1]*ds[2]*ds[3]*ds[4]>0 else -1)==sign for ds in classes)
        for prime in (5,):
            result=prime_test(sign,classes,prime)
            if result:
                cert[sign]=result;print(sign,result,flush=True);break
        assert sign in cert
    (ROOT/ROW/'class_chabauty.json').write_text(json.dumps(cert,indent=1))
