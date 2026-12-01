"""Rank-zero elliptic quotient and exceptional fibres of b10d74ed61386a94."""
import json
from pathlib import Path
from cypari2 import Pari

ROOT = Path(__file__).resolve().parents[1]
ROW = '0,596,599,601'
TAG = 'b10d74ed61386a94'


def model(par):
    # PARI's x has higher priority than y. Here they denote k and r.
    k, r = par('x'), par('y')
    forms = json.loads((ROOT/'refl/four_low_batch'/ROW/'model.json').read_text())['forms']
    f = par(forms[TAG].replace('k', 'x').replace('r', 'y'))
    data = json.loads((ROOT/'disproof/four_mark_torsion9.json').read_text())
    n, m = [par(g.replace('k', 'x').replace('r', 'y')) for g in data]
    return k, r, f, n, m


def certificates(par):
    k, r, f, n, m = model(par)
    left = (r-2)**2*(4*n**3-3*n*n*m-54*n*m*m+117*m**3) - 9*r*r*m*(3*n-11*m)**2
    h = left/f
    assert par.denominator(h, 1) == 1 and h.type() == 't_POL' and h*f == left
    a, b, g = par.gcdext(f, m)
    assert g == 1
    lcm = par.lcm([v.polcoef(j,k).denominator() for v in (a,b) for j in range(v.poldegree(k)+1)])
    a, b = a*lcm, b*lcm
    primitive = 96*r**10-3056*r**9+18160*r**8-25984*r**7+2666*r**6+11727*r**5-2775*r**4-1026*r**3+324*r**2-45*r+9
    exceptional = (r-2)**2*r**16*(2*r-1)**4*primitive**2
    scale = lcm/exceptional
    assert scale == int(scale) != 0 and a*f+b*m == scale*exceptional
    return [f,n,m,h,a,b], int(scale)


def main():
    par = Pari(); par.default('nbthreads',1)
    k, r, f, n, m = model(par)
    certificates(par)
    curve = par.ellinit([1,-1,1,-14,29])
    assert list(par.ellrank(curve)[:2]) == [0,0]
    order, structure, generators = par.elltors(curve)
    assert order == 9 and list(structure) == [9]
    abscissae = [par.ellmul(curve,generators[0],j)[0] for j in range(1,9)]
    assert all(t.denominator() == 1 for t in abscissae)
    xs = set(map(int,abscissae))
    assert xs == {-3,1,3,9}
    pairs = set()
    for a in [None,*sorted(xs)]:
        cut = m if a is None else n-a*m
        res = par.polresultant(f,cut,k)
        assert res
        for rr in par.nfroots(None,res):
            common = par.gcd(f.subst(r,rr),cut.subst(r,rr))
            assert common
            pairs.update((str(rr),str(kk)) for kk in par.nfroots(None,common))
    assert {str(v) for v in par.nfroots(None,f.subst(r,2))} == {'0'}
    assert pairs == {('0','1'),('1/2','0'),('2','0'),('-1/2','8/9'),('-1/2','1'),
                     ('1/3','3/4'),('1/3','27/32'),('-1','27/32'),('1/2','8/9'),('1','1')}
    print('rank 0, torsion C9; nontrivial torsion abscissae', sorted(xs))
    print('original affine candidates', sorted(pairs))


if __name__ == '__main__':
    main()
