"""Degree-three projection of the genus-four quotient shared by three models."""
from argparse import ArgumentParser
from subprocess import run
from tempfile import NamedTemporaryFile

from cypari2 import Pari
import sympy as S

from double_piezas_genus2 import adjoints
from double_piezas_sieve import HERE, CURVES, decode_fibre, load, projection, residue_tables, simple_pole_possible


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, required=True)
    args = parser.parse_args()
    par = Pari()
    par.allocatemem(64 * 1024**2, 512 * 1024**2, silent=True)
    par.default('nbthreads', 1)
    curve = next(c for c in CURVES if c.chart == 'H27' and c.bidegree == (5, 5))
    data = load(par, curve)
    x, y, f = projection(curve, *data[:2], data[3])
    a, b, c, d = adjoints(par, f, x, y, 4)
    L, M = 2*a-c+4*d, -22*a+b-5*c+4*d
    to_pari = lambda v: par(str(v).replace('**', '^')).subst('u', x).subst('z', y)
    assert not to_pari(S.expand(L*M + 8*a*(5*a+6*d))) % f
    n, den = map(to_pari, S.cancel(L/a).as_numer_denom())
    k = par('trigonal_coordinate')
    equations = par.factor(par.polresultant(f, n-k*den, y))[0]
    g, = [factor for factor in equations if factor.poldegree(k)]
    assert g.poldegree(x) == 3
    lam = par.Mod(x, g)
    assert par.gcd(f.subst(x, lam), (n-k*den).subst(x, lam)).poldegree(y) == 1
    print('TRIGONAL', g, flush=True)
    exceptional = par.polresultant(f, den, y)
    for h in equations:
        if not h.poldegree(k):
            exceptional *= h
    visited = set()
    primes = list(map(int, S.primerange(2, 338)))

    def decode_k(kk, xx):
        poly = f.subst(x, xx)
        if kk is not None:
            poly = par.gcd(poly, (n-kk*den).subst(x, xx))
        assert poly
        if poly.poldegree(y) <= 0:
            return
        for yy in par.nfroots(None, poly):
            pair = str(xx), str(yy)
            if pair in visited:
                continue
            visited.add(pair)
            flag = decode_fibre(par, curve, xx, yy, data)
            print('TRIG POINT', kk, xx, yy, flag, flush=True)

    for xx in par.nfroots(None, exceptional):
        decode_k(None, xx)
    with NamedTemporaryFile(mode='w+', dir=HERE) as residues, NamedTemporaryFile(mode='w+', dir=HERE) as out:
        for p, mask in residue_tables(par, g, par(1), k, x, primes, False, False):
            residues.write(f'{p} {mask} {int(simple_pole_possible(par, g, k, x, p))}\n')
        residues.flush()
        H = str(args.height)
        run([str(HERE/'projection_sieve'), H, H, residues.name], stdout=out, check=True)
        out.seek(0)
        total = 0
        for row in out:
            a, b = map(int, row.split())
            kk = par(a) / b
            poly = g.subst(k, kk)
            assert poly
            for xx in par.nfroots(None, poly):
                decode_k(kk, xx)
            total += 1
    print('TRIG DONE', args.height, 'exact fibres', total, 'quotient points incl boundary', len(visited), flush=True)


if __name__ == '__main__':
    main()
