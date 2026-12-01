"""Exact four-omission cut and rational intersections for 315,316,560,579."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp
from cypari2 import Pari
from flint import fmpz_mpoly, fmpz_mpoly_ctx

ROOT = Path(__file__).resolve().parents[1]
DATA = json.loads((ROOT/'disproof/four_mark_omission_map.json').read_text())
ROW = DATA['row']
TAGS = {int(i): tag for i,tag in DATA['excluded'].items()}

def common_fourth(A, S, t):
    """Scaled triples (a*a1,a*a2,a*a3) and (A,ab,ac), where A=a² and S=a(b+c)."""
    R1 = 2*S - A
    R2 = S**2 - A*(12+4*t+6/t) - A*R1
    R3 = A*S*(6*t+4)/t**2 - A*R2
    p = -2*R1 - 4*R3/A
    q = R1**2 - 4*(A+R2)
    h = -2*(A+S) - 4*A*t
    j = (A+S)**2 - 4*(A+A*S+A*t)
    return (q-j)**2 - p*(q-j)*(p-h) + q*(p-h)**2

def signed_plane():
    _, r, v = sp.field('r,v',sp.QQ)
    U = r**2*v
    t = U/(1+r)**2-1
    A = (U-1)*(v-1)/t
    S = U+v-2
    numerator = common_fourth(A,S,t).numer.as_expr()
    r,v = sp.symbols('r v')
    _, factors = sp.factor_list(numerator)
    [(signed, multiplicity)] = [(f,e) for f,e in factors if f != v]
    assert multiplicity == 1 and dict(factors)[v] == 4
    return signed, r, v

def necessary_cut(model):
    signed, r, v = signed_plane()
    u = sp.Symbol('u')
    poly = sp.Poly(sp.resultant(signed, r**2*v-u, r), v, u)
    projected = sp.Poly(sp.sympify(model['factors'][3]),v,u)
    # Elimination can contribute a power of v, which is positive on the ordinary chart.
    while not poly.eval(v,0):
        poly = poly.exquo(sp.Poly(v,v,u))
    assert poly.monic() == projected.monic()
    print('signed cut degrees',sp.degree(signed,r),sp.degree(signed,v),'unsigned factor #3',flush=True)

def symmetric_plane():
    _, B, t = sp.field('B,t',sp.QQ)
    A = (t*t*B*B+(6*t+4)*B-(3+4*t))/(4*(t+1)**3)
    eq = common_fourth(A,A-B,t).numer.as_expr()
    B,t = sp.symbols('B t')
    factors = sp.factor_list(eq)[1]
    [(f, multiplicity)] = [(g,e) for g,e in factors if sp.degree(g,B)>0 and sp.degree(g,t)>0]
    assert multiplicity == 1
    return f, B, t

def symmetric(f, ctx):
    s,p = ctx.gens()
    powers = [ctx.constant(2),s]
    for _ in range(2, int(max(f.degrees()))+1):
        powers.append(s*powers[-1]-p*powers[-2])
    g = ctx.constant(0)
    for (i,j),c in f.to_dict().items():
        if i>=j:
            g += c*p**j*(powers[i-j] if i>j else 1)
    v,u = f.context().gens()
    assert g.compose(v+u,v*u) == f
    return g

def rational_intersections(model):
    par = Pari()
    par.default('nbthreads',1)
    par.allocatemem(128<<20,512<<20,silent=True)
    plane = fmpz_mpoly_ctx.get(('v','u'))
    ctx = fmpz_mpoly_ctx.get(('s','p'))
    from hashlib import sha256
    for i,tag in {**TAGS,3:DATA['survivor']}.items():
        canonical = str(fmpz_mpoly(model['factors'][i],plane)).replace('v','k').replace('u','r')
        assert sha256(canonical.encode()).hexdigest()[:16] == tag
    f = [symmetric(fmpz_mpoly(model['factors'][i],plane),ctx) for i in range(5)]
    s,p = map(par,('s','p'))
    special = {1:Fraction(1,121),2:Fraction(1,16)}
    for i,tag in TAGS.items():
        res = f[i].resultant(f[3],'s')
        poly = par.Polrev([int(res[0,j]) for j in range(res.degrees()[1]+1)],p)
        products = {Fraction(str(a)) for a in par.nfroots(None,poly)}
        assert products == {0,Fraction(1,4),1} | ({special[i]} if i in special else set())
        sums = {}
        for q in sorted(products-{0}):
            a,b = (par(str(h)).subst(p,par(str(q))) for h in (f[i],f[3]))
            possible = {Fraction(str(a)) for a in par.nfroots(None,par.gcd(a,b))}
            assert possible == ({Fraction(-10,121)} if q==Fraction(1,121) else {1+q})
            sums[str(q)] = list(map(str,possible))
        print('factor',i,tag,'product resultant degree',poly.poldegree(),'nonzero rational fibres',sums,flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--intersections',action='store_true',help='also compute the four large integer resultants')
    model = json.loads((ROOT/'regconf/four_mark_batch'/ROW/'model.json').read_text())
    necessary_cut(model)
    f,B,t = symmetric_plane()
    from four_genus import get_genus
    k,r = sp.symbols('k r')
    genus = get_genus(str(f.subs({B:k,t:r})).replace('**','^'))
    assert genus['low']==genus['high']==3 and genus['abs_certificate']
    print('symmetric quotient',genus,flush=True)
    if parser.parse_args().intersections:
        rational_intersections(model)
