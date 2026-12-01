"""Construct and verify the degree-120 tritangent field by finite-field elimination and Hensel lifting."""
import json
from math import gcd, isqrt
from pathlib import Path
import re
import subprocess
import os

import sympy as sp
from flint import fmpz_mod_poly_ctx
from cypari2 import Pari

HERE = Path(__file__).resolve().parent
PRIME = 65521
DEGREE = 120
VARIABLES = sp.symbols('a c p q r b')

def equations():
    x = sp.Symbol('x')
    a,c,p,q,r,b = VARIABLES
    n, d = -(a+b*x), c+x
    f = sp.Poly((-4*x**2+6*x-2)*d**3 + (3*x**3-6*x**2-2*x+3)*n*d**2
                + (3*x**3+x**2-3*x-1)*n**2*d + (x**2+x)*n**3,x)
    square = sp.Poly((x**3+p*x**2+q*x+r)**2,x)
    return [sp.Poly(f.nth(i)-f.nth(6)*square.nth(i),*VARIABLES) for i in range(6)]

def seed(eqs):
    data = [str(f.as_expr()).replace('**','^').replace(' ','') for f in eqs]
    ring = f'{PRIME},(a,c,p,q,r,b)'
    script = '\n'.join([f'ring R={ring},dp;', 'option(redSB);','ideal I='+','.join(data)+';',
                         'LIB "elim.lib";', 'ideal J=sat(I,(a-b*c)*b*(b-1));','print(vdim(J));',
                         f'ring S={ring},lp;', 'ideal B=fglm(R,J);','short=0;print(B);','quit;'])
    cas = HERE.parent/'refl/.four-cas/usr'
    env = os.environ.copy()
    executable = 'Singular'
    if (cas/'bin/Singular').exists():
        env['LD_LIBRARY_PATH'] = str(cas/'lib')+':'+env.get('LD_LIBRARY_PATH','')
        executable = str(cas/'bin/Singular')
    output = subprocess.run([executable,'-q'],input=script,text=True,capture_output=True,env=env,check=True).stdout
    return parse_seed(output)

def parse_seed(output):
    lines = output.strip().replace(',','').splitlines()
    assert int(lines[0])==DEGREE and len(lines)==7
    def coefficients(s):
        out = [0]*(DEGREE+1)
        for part in re.findall(r'[+-]?[^+-]+',s):
            co,_,exp = part.partition('b')
            co = co.rstrip('*')
            out[int(exp[1:] or 1) if 'b' in part else 0] = int(co+'1' if co in ('','+','-') else co)
        return out
    h = coefficients(lines[1]); assert h[-1]==1
    d = {s[0]:[-c for c in coefficients(s[1:])] for s in lines[2:]}
    return h,[d[str(x)] if str(x)!='b' else [0,1] for x in VARIABLES]

def evaluations(eqs,jets,coords,h,ring):
    powers = [[ring.one(),c,c.mul_mod(c,h)] for c in coords]
    for c,cs in zip(coords,powers):cs.append(cs[-1].mul_mod(c,h))
    monomials = {}
    def evaluate(poly):
        out = ring.zero()
        for exps,co in poly:
            if exps not in monomials:
                term = ring.one()
                for j,e in enumerate(exps):
                    if e:term = term.mul_mod(powers[j][e],h)
                monomials[exps] = term
            out += monomials[exps]*co
        return out
    return [evaluate(f) for f in eqs],[[evaluate(df) for df in row] for row in jets]

def matmul(a,b,h,zero):
    return [[sum((u.mul_mod(v,h) for u,v in zip(row,col)),zero) for col in zip(*b)] for row in a]

def inverse(a,h,ring):
    n = len(a); m=[row+[ring(int(i==j)) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        i = next(i for i in range(j,n) if m[i][j].gcd(h).is_one())
        m[j],m[i] = m[i],m[j]
        u=m[j][j].inverse_mod(h)
        m[j]=[w.mul_mod(u,h) for w in m[j]]
        for i in range(n):
            if i!=j:
                z=m[i][j]; m[i]=[w-z.mul_mod(v,h) for w,v in zip(m[i],m[j])]
    return [row[n:] for row in m]

def reconstruct(n,modulus):
    bound=isqrt(modulus//2); r,s=modulus,n%modulus; u,v=0,1
    while s>bound:
        q=r//s; r,s=s,r-q*s; u,v=v,u-q*v
    if not v or abs(v)>bound or gcd(s,v)!=1 or gcd(v,modulus)!=1:return None
    return (s,v) if v>0 else (-s,-v)

def equations_over_Q(scalar_polys):
    from flint import fmpq_poly, fmpq, fmpz_poly
    polys=[fmpq_poly([fmpq(n,d) for n,d in co]) for co in scalar_polys]
    h,*nums=polys
    assert h.degree()==DEGREE
    b=fmpq_poly([0,1]); a,c,p,q,r=nums; dh=h.derivative()
    assert h.gcd(dh).is_one() and h.gcd(a-b*c).is_one() and h.gcd(b*(b-1)).is_one()
    # Both sides have degree six in the free coordinate. All coefficients are
    # cleared of the common denominator h'(b) before reduction modulo h.
    for x in range(7):
        n,d=-(a+b*dh*x),c+dh*x
        f=(-4*x*x+6*x-2)*d**3+(3*x**3-6*x*x-2*x+3)*n*d*d+(3*x**3+x*x-3*x-1)*n*n*d+(x*x+x)*n**3
        root=dh*x**3+p*x*x+q*x+r
        if (f-3*b*(b-1)*dh*root**2)%h: return False
    primitive=fmpz_poly([int(c*h.denom()) for c in h.coeffs()])
    fac=primitive.factor()[1]
    return len(fac)==1 and fac[0][0].degree()==DEGREE and fac[0][1]==1

def traces(coords,h,ring,modulus):
    """Characteristic polynomial and the five trace numerators for coordinates times its derivative."""
    n=DEGREE; hcoef=[int(h[i]) for i in range(n+1)][::-1]
    s=[n]
    for j in range(1,2*n):
        total=sum(hcoef[i]*s[j-i] for i in range(1,min(j,n+1)))
        if j<=n:total+=j*hcoef[j]
        s.append(-total%modulus)
    def weights(pol):
        cs=[int(z) for z in pol.coeffs()]
        return [sum(c*v for c,v in zip(cs,s[k:]))%modulus for k in range(n)]
    base=coords[-1]; wp=[weights(v) for v in [ring.one(),*coords[:-1]]]
    cols=[[] for _ in wp]; power=ring.one()
    for k in range(n+1):
        vals=list(map(int,power.coeffs()))
        for w,col in zip(wp,cols):col.append(sum(z*c for z,c in zip(w,vals))%modulus)
        power=power.mul_mod(base,h)
    g=[1]
    for j in range(1,n+1):
        g.append(-sum(g[i]*cols[0][j-i] for i in range(j))*pow(j,-1,modulus)%modulus)
    nums=[[sum(g[i]*col[j-i] for i in range(j+1))%modulus for j in range(n)] for col in cols[1:]]
    return [row[::-1] for row in [g,*nums]]

def build():
    symbolic=equations(); h0,first=seed(symbolic)
    def terms(f):return [(e,int(v)) for e,v in f.terms() if v]
    eqs=[terms(f) for f in symbolic]; jets=[[terms(f.diff(j)) for j in VARIABLES] for f in symbolic]
    modulus=PRIME; ring=fmpz_mod_poly_ctx(modulus); h=ring(h0); coords=list(map(ring,first))
    errors,jac=evaluations(eqs,jets,coords,h,ring); assert not any(errors)
    inv=inverse(jac,h,ring); previous=None
    for step in range(10):
        vals=traces(coords,h,ring,modulus)
        coeffs=[[reconstruct(x,modulus) for x in row] for row in vals]
        complete=all(all(v is not None for v in row) for row in coeffs)
        print('precision bits',modulus.bit_length(),'all coefficients reconstructed',complete,flush=True)
        if complete and coeffs==previous:
            assert equations_over_Q(coeffs)
            (HERE/'trigonal_tritangents.json').write_text(json.dumps(coeffs,separators=(',',':'))+'\n')
            return
        previous=coeffs; modulus*=modulus; ring=fmpz_mod_poly_ctx(modulus); h=ring(h0)
        def lift(x):return ring([int(v) for v in x.coeffs()])
        coords=list(map(lift,coords)); inv=[list(map(lift,row)) for row in inv]
        err,jac=evaluations(eqs,jets,coords,h,ring)
        change=matmul(inv,[[v] for v in err],h,ring.zero()); coords=[v-d[0] for v,d in zip(coords,change)]
        err,jac=evaluations(eqs,jets,coords,h,ring); assert not any(err)
        prod=matmul(jac,inv,h,ring.zero()); corr=[[2*int(i==j)-p for j,p in enumerate(row)] for i,row in enumerate(prod)]
        inv=matmul(inv,corr,h,ring.zero())
    raise ArithmeticError('rational reconstruction did not stabilize')

def dyadic_residue_degree(par, w):
    # A 2-maximal integral basis suffices for O/2. Its nilradical has
    # nilpotence index at most d, so six squarings kill it for d <= 64.
    d = int(w.poldegree())
    assert d <= 64
    basis = list(par.nfbasis([w,[2]]))
    def columns(polys):
        return par.matrix(d,d,[v.polcoef(i) for v in polys for i in range(d)]).mattranspose()
    frobenius = par.Mod(1,2)*columns(basis).matsolve(columns([(v*v)%w for v in basis]))
    return int(par.matrank(frobenius**6))


def odd_kummer_character(data, par, prime, local, factors):
    from flint import nmod_poly
    def poly(entries):
        return nmod_poly([n*pow(d,-1,prime) % prime for n,d in entries],prime)
    h,A,C = map(poly,data[:3])
    b = nmod_poly([0,1],prime)
    deriv = h.derivative()
    bits = []
    for degree,disc_order,constant in factors:
        w, = [w for w in local if w.poldegree()==degree and
              int(par.valuation(w.poldisc(),prime)) == disc_order and
              (constant is None or int(w.polcoef(0))%prime == constant)]
        g = nmod_poly([int(w.polcoef(j))%prime for j in range(degree+1)],prime).factor()[1]
        assert len(g)==1
        g,e = g[0]
        d = g.degree()
        assert e in (1,2) and (degree==1 or int(par.valuation(w.poldisc(),prime)) == d*(e-1))
        # The local power basis is maximal. At e=2, g(b) is a uniformizer,
        # so the first nonzero residues of A and h' give their ratio.
        if e==2:
            assert not A%g and not C%g and not deriv%g
            numA,numC,den = A.derivative(),C.derivative(),deriv.derivative()
        else:
            numA,numC,den = A,C,deriv
        gcd,inv,_ = den.xgcd(g)
        assert gcd.is_one()
        a,c = numA*inv %g,numC*inv %g
        signs=[]
        for value in (a+b,a+b+c+1,b):
            residue = int(g.resultant(value))
            assert residue
            signs.append(int(pow(residue,(prime-1)//2,prime)!=1))
        bits.append(signs)
    result = [sum(v)%2 for v in zip(*bits)]
    print('Kummer character',prime,result)
    return result


def field_data(data):
    par=Pari(); par.allocatemem(48<<20,384<<20,silent=True); par.default('nbthreads',1)
    h=par.Polrev([par(a)/d for a,d in data[0]],'x')
    assert par.polsturm(h)==8
    for prime,k,expected in [(2,128,290),(3,24,48),(19,4,28),(32189,4,28)]:
        local=[]; lifted=[]
        for f in par.factorpadic(h,prime,k)[0]:
            w=par.liftall(f/f.pollead()); d=int(w.poldegree())
            v=int(par.valuation(w.poldisc(),prime)) if d>1 else 0
            # For an irreducible monic w and a root u, v_p(w'(u)) = v/d.
            # Hensel on the true factor at u gives a root in Q_p(u).
            assert k*d>2*v and len(par.factorpadic(w,prime,2)[0])==1
            assert all(par.padicprec(z,prime)>=k for z in f.Vec())
            u=int(par.valuation(par.nfdisc([w,[prime]]),prime)) if d>1 else 0
            if prime == 2:
                residue_degree = dyadic_residue_degree(par,w)
                assert residue_degree == {24:1,32:1,64:2}[d]
                print('dyadic (degree, ramification, residue degree)', (d,d//residue_degree,residue_degree))
            elif prime in (19,32189):
                assert u == 0 or 2*u == d
            local.append((d,u)); lifted.append(w)
        assert sum(d for d,_ in local)==120 and sum(u for _,u in local)==expected
        print('prime',prime,'(local degree, discriminant exponent)',sorted(local))
        if prime==19:
            assert odd_kummer_character(data,par,prime,lifted,[(1,0,3),(6,3,121%19)]) == [0,1,1]
        if prime==32189:
            # This unramified factor certifies even valuation of any rational
            # scalar representing a combination of the three known units.
            assert odd_kummer_character(data,par,prime,lifted,[(4,0,None)]) == [0,0,0]
            assert odd_kummer_character(data,par,prime,lifted,[(12,6,21252)]) == [0,1,0]
    print('signature (8,56), field discriminant 2^290 * 3^48 * 19^28 * 32189^28')

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',action='store_true',help='rebuild the rational representation from the reduction at 65521')
    args=parser.parse_args()
    if args.build:build()
    data=json.loads((HERE/'trigonal_tritangents.json').read_text())
    assert equations_over_Q(data)
    print('Degree 120, irreducible; tritangent identity exact.')
    field_data(data)
