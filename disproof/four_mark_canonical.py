"""Good reductions and exact Frobenius polynomials of the open genus-four factor 692edd46ec37d59f."""
import json
from itertools import combinations, product
from pathlib import Path

import sympy as sp
from cypari2 import Pari

ROOT = Path(__file__).resolve().parents[1]


def smooth(equations, coordinates, prime):
    minors = [equations[0].diff(i)*equations[1].diff(j)-equations[0].diff(j)*equations[1].diff(i)
              for i,j in combinations(coordinates,2)]
    for i, pivot in enumerate(coordinates):
        chart = dict.fromkeys(coordinates[:i],0); chart[pivot] = 1
        ideal = [f.subs(chart) for f in (*equations,*minors)]
        if any(f.is_Integer and int(f)%prime for f in ideal):
            continue
        gb = sp.groebner(ideal,*(coordinates[i+1:] or (pivot,)),modulus=prime,order='grevlex')
        if gb.polys[0].as_expr() != 1:
            return False
    return True


def counter(par, equations, coordinates):
    a,b,c,d = coordinates
    x,y,z = [par(s) for s in ('abscissa','ordinate','height4')]
    def affine(f):
        value = f.subs({a:sp.Symbol('abscissa'),b:1,c:sp.Symbol('ordinate'),d:sp.Symbol('height4')})
        return par(str(value).replace('**','^'))
    q,h = map(affine,equations)
    res = par.polresultant(q,h,z)
    qinf,hinf = (affine(f.subs({a:1,b:0})) for f in equations)
    resinf = par.polresultant(qinf,hinf,z)
    qbase,hbase = (affine(f.subs({a:0,b:0,c:1})) for f in equations)
    last = [int(f.subs({a:0,b:0,c:0,d:1})) for f in equations]
    def count(prime,degree):
        v = par.ffgen(prime**degree,'g'); unit = v**0
        basis = [v**i for i in range(degree)]
        elements = [sum(i*s for i,s in zip(w,basis)) for w in product(range(prime),repeat=degree)]
        def fibre(q,h,res):
            total = 0
            for yy in (par.polrootsmod(res,v) if res else elements):
                gcd = par.gcd(q.subst(y,yy),h.subst(y,yy))
                assert gcd
                total += len(par.polrootsmod(gcd,v))
            return total
        # b=1, followed by b=0,a=1 and the base line a=b=0.
        rr,qq,hh = [f*unit for f in (res,q,h)]
        total = sum(fibre(qq.subst(x,t),hh.subst(x,t),rr.subst(x,t)) for t in elements)
        total += fibre(qinf*unit,hinf*unit,resinf*unit)
        return total+len(par.polrootsmod(par.gcd(qbase*unit,hbase*unit),v))+int(all(s%prime==0 for s in last))
    return count


def main():
    par = Pari(); par.default('nbthreads',1)
    data = json.loads((ROOT/'disproof/four_mark_canonical.json').read_text())
    forms = json.loads((ROOT/'refl/four_low_batch'/data['row']/'model.json').read_text())['forms']
    f = sp.Poly(forms[data['factor']],*sp.symbols('r k'))
    maps = [sp.Poly(s,*f.gens) for s in data['adjoints']]
    mons = sorted(set.union(*(set(m.monoms()) for m in maps)))
    assert all(m.degree(f.gens[1]) < f.degree(f.gens[1]) for m in maps)
    assert sp.Matrix([[m.coeff_monomial(t) for t in mons] for m in maps]).rank() == 4
    coords = sp.symbols('a b c d')
    equations = list(map(sp.sympify,(data['quadric'],data['cubic'])))
    count = counter(par,equations,coords)
    for prime, expected in ((7,[16,68,322,2384]),(13,[22,158,2050,29042])):
        assert smooth(equations,coords,prime)
        counts = [count(prime,n) for n in range(1,5)]
        assert counts == expected
        traces = [prime**i+1-n for i,n in enumerate(counts,1)]
        coeff = [1]
        for j in range(1,5):
            term = -sum(coeff[j-i]*traces[i-1] for i in range(1,j+1))
            assert term%j == 0
            coeff.append(term//j)
        char = par.Pol(coeff+[coeff[j]*prime**(4-j) for j in range(3,-1,-1)])
        factors = par.factor(char)
        assert sorted(int(g.poldegree()) for g in factors[0]) == ([2,2,4] if prime==7 else [4,4])
        print(prime,counts,factors)


if __name__ == '__main__':
    main()
