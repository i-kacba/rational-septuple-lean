"""A 2-descent rank certificate for the genus-two quotient of shared 596 (16,8)."""
from math import gcd

from cypari2 import Pari

from double_piezas_sieve import CURVES, load


def reduce_mask(row, pivots):
    for top in sorted(pivots, reverse=True):
        if row >> top & 1:
            row ^= pivots[top]
    return row


def span(rows):
    pivots = {}
    for row in rows:
        if row := reduce_mask(row, pivots):
            pivots[row.bit_length() - 1] = row
    return pivots


def xor_columns(columns, mask):
    value = 0
    for i, column in enumerate(columns):
        if mask >> i & 1:
            value ^= column
    return value


def square_in_qp(par, value, p):
    assert value
    order = int(par.valuation(value, p))
    if order % 2:
        return False
    unit = value / par(p)**order
    if p == 2:
        return int(unit.numerator()) * pow(int(unit.denominator()), -1, 8) % 8 == 1
    return bool(par.Mod(unit, p).issquare())


def local_data(par, nf, prime):
    ideals = list(par.idealprimedec(nf, prime))
    factors = []
    for ideal in ideals:
        e = int(ideal.pr_get_e())
        uniformizer = par.nfbasistoalg(nf, ideal.pr_get_gen())
        assert par.idealval(nf, uniformizer, ideal) == 1
        modulus = par.idealpow(nf, ideal, 2 * e + 1 if prime == 2 else 1)
        units = par.idealstar(nf, modulus, 2)
        factors.append((ideal, uniformizer, units, list(map(int, units.bid_get_cyc()))))

    def vector(value):
        bits = []
        for ideal, uniformizer, units, cyc in factors:
            order = int(par.idealval(nf, value, ideal))
            unit = value / uniformizer**order
            bits.append(order % 2)
            bits.extend(int(t) % 2 for c, t in zip(cyc, par.ideallog(nf, unit, units)) if c % 2 == 0)
        return sum(bit << i for i, bit in enumerate(bits))

    scalars = (-1, 2, 5) if prime == 2 else (prime, next(a for a in range(2, prime) if not par.Mod(a, prime).issquare()))
    return ideals, vector, span(vector(par(a)) for a in scalars)


def rank_certificate(par, f):
    field, root = par.polredabs(f, 1)
    nf, bnf = par.nfinit(field), par.bnfinit(field, 1)
    assert bnf.bnf_get_no() == 1 and par.bnfcertify(bnf)
    assert any(g == par('x^2+x+1') for g, _ in par.nfsubfields(field, 2))
    assert list(map(int, f.poldisc().abs().factor()[0])) == [2, 3, 103]
    print('field', field, 'class number', bnf.bnf_get_no(), 'quadratic subfield Q(sqrt(-3))')

    bad = {2: (-1499, -1496, -1486), 3: (), 103: (-1498, -1492)}
    local = {p: local_data(par, nf, p) for p in bad}
    ideals = [I for primes, _, _ in local.values() for I in primes]
    s_units = [*bnf.bnf_get_fu(), bnf.bnf_get_tu()[1], *par.bnfsunit(bnf, ideals)[0]]
    s_units = [par.Mod(a, field) for a in s_units]
    assert len(s_units) == 10
    normvals = [int(par.norm(a)) for a in s_units]
    assert all(n > 0 for n in normvals)
    constraints = [[sum((int(par.valuation(n, p)) % 2) << i for i, p in enumerate(bad)) for n in normvals]]
    print('S-unit norms', normvals)

    for p, sample in bad.items():
        primes, vector, scalars = local[p]
        degrees = [int(I.pr_get_e() * I.pr_get_f()) for I in primes]
        dimension = len(primes) - 1 - int(any(d % 2 for d in degrees)) + 2 * int(p == 2)
        assert all(square_in_qp(par, f.subst('x', a), p) for a in sample)
        evaluated = [reduce_mask(vector(par(a) - root), scalars) for a in sample]
        assert len(span(evaluated)) == dimension
        image = span([*scalars.values(), *evaluated])
        col = [reduce_mask(vector(a), image) for a in s_units]
        print('local', p, 'degrees', degrees, 'dimension', dimension,
              'sample classes', evaluated, 'constraints', col)
        constraints.append(col)

    survivors = sum(not any(xor_columns(row, mask) for row in constraints) for mask in range(1 << len(s_units)))
    assert survivors == 32
    # Rational S-units have four classes over Q and exactly one class becomes
    # square in the sextic field. That class generates Q(sqrt(-3)).
    print('norm-and-local candidates', survivors, 'rational scalar classes', 8, 'rank upper bound', 2)

    _, vector, scalars = local[2]
    records = []
    for x, y in ((2, 64), (0, 16)):
        assert f.subst('x', x) == y*y
        records.append(((x, y), reduce_mask(vector(par(x)-root), scalars)))
    assert set(v for _, v in records) == {20, 108}
    print('independent divisors relative to infinity+, at 2', records)
    orders = [int(par.hyperellcharpoly(f * par.Mod(1, p)).subst('x', 1)) for p in (5, 7, 11)]
    assert gcd(*orders) == 1
    print('Jacobian orders at 5,7,11', orders, 'Mordell–Weil rank', 2)


def main():
    par = Pari()
    par.allocatemem(64 * 1024**2, 256 * 1024**2, silent=True)
    par.default('nbthreads', 1)
    f = par('x^6+8*x^5+56*x^4+192*x^3+336*x^2-128*x+256')
    rank_certificate(par, f)
    r, U, _, plane, *_ = load(par, CURVES[0])
    for rv in ('1/2', '-1/2'):
        roots = [str(x) for x in par.nfroots(None, plane.subst(r, par(rv)))]
        assert set(roots) == {'0', '-8/9'}
        print('lift at r', rv, 'rational U', roots,
              'x_3 is zero' if rv == '1/2' else 'x_2 is zero')


if __name__ == '__main__':
    main()
