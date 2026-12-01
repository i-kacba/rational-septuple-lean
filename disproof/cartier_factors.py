"""Ordinary Frobenius factors from the dualizing differentials of the census planes."""
from itertools import product
from pathlib import Path
import sys
from ctypes.util import find_library
import cypari2
from cypari2 import Pari

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'regconf'))
from double_piezas_sieve import CURVES


_packed_operations = None


def packed_operations(par):
    global _packed_operations
    if _packed_operations is None:
        libs=Path(cypari2.__file__).resolve().parents[1]/'cypari2.libs'
        lib=next(libs.glob('libpari*.so*'),None) or find_library('pari')
        par.install('RgX_to_Flx','GL','smallpoly',str(lib))
        par.install('Flx_powu','GLL','smallpow',str(lib))
        _packed_operations=par('smallpoly'),par('smallpow')
    return _packed_operations


def plane(par, c):
    f = par((Path(__file__).resolve().parents[1]/'regconf'/(c.name+'.txt')).read_text().strip())
    variables = {str(z):z for z in f.variables()}
    x,y = (variables[k] for k in (('r_product','u_cross') if c.chart=='shared' else ('h27t','h27w')))
    return f,x,y


def certify_integral(par,f,x,y,p):
    # A full-degree irreducible specialization forces F_p irreducibility in positive
    # y-degree. Primitive y-coefficients exclude vertical components. A smooth rational
    # point then lies on a unique geometric component, forcing geometric irreducibility.
    a,b=[int(f.poldegree(v)) for v in (x,y)]
    fm=f*par.Mod(1,p)
    if fm.poldegree(y)!=b or fm.poldegree(x)!=a: return False
    c=par(0)
    for i in range(b+1):c=par.gcd(c,fm.polcoef(i,y))
    if c.poldegree(x)>0:return False
    irr=smooth=False
    for t in range(p):
        fibre=fm.subst(x,t)
        if fibre.poldegree(y)==b and par.polisirreducible(fibre):irr=True
        if fibre:
            for u in par.polrootsmod(fibre,p):
                if fibre.deriv(y).subst(y,u) or fm.deriv(x).subst(x,t).subst(y,u):smooth=True;break
        if irr and smooth:return True
    return False


def branch_lengths(par,f,x,y,p):
    # A branch over a closed point of degree d on either base line has length
    # d*j, where j is at most the degree of that projection. Singular points
    # lie in both branch divisors (or over a projective infinity).
    fm=f*par.Mod(1,p)
    possibilities=[]
    for base,fibre in ((x,y),(y,x)):
        disc=fm.poldisc(fibre)
        assert disc != 0
        degrees={1}|{int(h.poldegree(base)) for h in par.factor(disc)[0]}
        possibilities.append({d*j for d in degrees for j in range(1,int(fm.poldegree(fibre))+1)})
    return possibilities[0]&possibilities[1]


def large_factors(par,f,x,y,p,parity=None,lengths=None):
    a,b=map(int,(f.poldegree(x),f.poldegree(y))); genus=(a-1)*(b-1)
    # The dualizing basis is x^(i-1)y^(j-1) dx/F_y. Cartier extracts
    # the terms with exponents (pI-1,pJ-1) of F^(p-1) times a basis monomial.
    stride=a*(p-1)+1; z=par('z'); coeff=[0]*(a+1+stride*b)
    for i,j in product(range(a+1),range(b+1)):coeff[i+stride*j]=f.polcoef(i,x).polcoef(j,y)
    # PARI's Flx representation stores one machine word per coefficient. This
    # keeps Kronecker substitutions of the large scale covers within memory.
    convert,power=packed_operations(par)
    raw=power(convert(par.Polrev(coeff,z),p),p-1,p)
    basis=list(product(range(1,a),range(1,b)))
    if parity is not None:
        # Pullback under x -> -x acts on x^(i-1) dx by (-1)^i.
        assert p != 2 and f.subst(x,-x) == f
        basis=[(i,j) for i,j in basis if i%2==parity]
    def entry(I,J,i,j):
        ix,iy=p*I-i,p*J-j
        if 0<=ix<stride and 0<=iy<=b*(p-1) and 1+ix+iy*stride<len(raw):return raw[1+ix+iy*stride]
        return 0
    H=par.matrix(len(basis),len(basis),[entry(I,J,i,j) for I,J in basis for i,j in basis])*par.Mod(1,p);chi=H.charpoly()
    out=[]
    for h,e in zip(*par.factor(chi)):
        d=int(h.poldegree());
        if h.polcoef(0)==0:continue
        # Roots of the characteristic polynomial of a permutation of at most
        # 2*p_a elements have order <= 2*p_a, including after reduction mod p.
        v=par.Mod(par('x'),h)
        if lengths is None:
            w=v;small=False
            for _ in range(1,2*genus+1):
                if w==1:small=True;break
                w=w*v
        else:
            small=any(v**k==1 for k in lengths if k<=2*genus)
        if not small:out.append((d,int(e),str(par.lift(h))))
    return out


def degrees(factors):
    return [d for d,m,_ in factors for _ in range(m)]


def subset_sums(degrees):
    result={0}
    for degree in degrees:
        result |= {a+degree for a in result}
    return result


PLANE_PRIMES = {
    'closure_H27_568_5x5': (17,),
    'closure_shared_567_10x5': (17,),
    'closure_shared_598_14x5': (17,),
    'closure_H27_568_6x5': (7,),
    'closure_shared_562_18x5': (23,),
    'closure_H27_563_13x11': (41,43,47),
    'closure_H27_595_13': (83,),
    'closure_H27_595_14': (41,),
    'closure_H27_562_5x8': (17,),
    'closure_shared_598_18x7': (37,),
    'closure_H27_598_9x9': (13,53),
    'closure_H27_600_16': (29,73),
}


def split596(par,c):
    f,x,y=plane(par,c)
    for p,parity in ((11,0),(71,1)):
        assert certify_integral(par,f,x,y,p)
        parts=[degrees(large_factors(par,f,x,y,p,i)) for i in (0,1)]
        assert list(map(sum,parts)) == [7,7] and parts[parity] == [7]
        if p==11:assert parts[1] == [3,4]
        print(c.name,p,'invariant and anti-invariant factors',parts,flush=True)


def main():
    par=Pari();par.allocatemem(128*1024**2,512*1024**2,silent=True);par.default('nbthreads',1)
    for c in CURVES:
        if sys.argv[1:] and c.name not in sys.argv[1:]:continue
        if c.name=='closure_shared_596_20x10':split596(par,c)
        if c.name not in PLANE_PRIMES:continue
        f,x,y=plane(par,c);g=c.quotient_genus;possible=set(range(1,g))
        for p in PLANE_PRIMES[c.name]:
            assert certify_integral(par,f,x,y,p)
            factors=large_factors(par,f,x,y,p)
            ds=degrees(factors)
            assert sum(ds)==g
            possible &= subset_sums(ds)
            print(c.name,p,'large-order factors',factors,'dimensions',sorted(possible),flush=True)
        assert not possible


if __name__=='__main__':
    main()
