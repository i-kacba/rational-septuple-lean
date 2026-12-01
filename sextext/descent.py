"""Full 2-descent on J(C_X), C_X: y^2 = prod_{i=1..6} (1 + x_i e), all Weierstrass points rational.

Model: send the root r_6 = -1/x_6 to infinity -> monic quintic U^2 = prod_{i=1..5} (W - W_i), W_i in Z.
x-T map  delta(P - oo) = (W(P) - W_i)_{i=1..5}  (usual rule at W = W_i), injective on J(Q)/2J(Q),
image in {(d_i) : prod d_i = square}.  Selmer group = classes unramified outside S={2, bad p} whose
localisations lie in the local images W_v.  dim W_p = 4 (odd p), 6 (p=2), 2 (oo) since J[2] is
rational; a run is COMPLETE when every computed W_v reaches that dimension (then Sel is exact).
rank J(Q) <= dim Sel - 4.  Lower bound: dim span(delta(known points)) - 4.

Local images are generated from J[2], random Q_p-points (exact rationals), and Q_p-rational
divisors cut out by random lines U = alpha W + beta (factorpadic of f - v^2): an irreducible
factor g gives the divisor div(g, v) with delta = ((-1)^deg g * g(W_i))_i.
"""
import random, sys, os
from math import gcd
from fractions import Fraction as F
from itertools import combinations
import cypari2
pari = cypari2.Pari()
try:
    pari.allocatemem(int(os.environ.get('PARI_STACK', 400 * 10**6)))
except Exception:
    pass


# ---------------------------------------------------------------- model
class Model:
    """Monic integral quintic model U^2 = prod_{i<5} (W - W_i) of y^2 = prod (1 + x_i e).
    6 entries: the root r_inf = -1/x_inf goes to infinity.  5 entries: W = L e (L = prod x_i)."""
    def __init__(self, xs, inf=5):
        xs = [F(x) for x in xs]
        self.xs = xs
        self.n = len(xs)
        L = 1
        for x in xs:
            L *= x
        if self.n == 6:
            order = [i for i in range(6) if i != inf] + [inf]
            r = [F(-1) / xs[i] for i in order]          # r[5] goes to infinity
            Lam = L
            for i in range(5):
                Lam *= (r[5] - r[i])
            W0 = [Lam / (r[i] - r[5]) for i in range(5)]
        else:
            assert self.n == 5
            order = list(range(5))
            r = [F(-1) / x for x in xs]
            Lam = L
            W0 = [L * ri for ri in r]
        self.order = order
        M = 1
        for w in W0:
            M = M * w.denominator // gcd(M, w.denominator)
        W1 = [w * M * M for w in W0]
        assert all(w.denominator == 1 for w in W1)
        c = W1[0]
        W2 = [int(w - c) for w in W1]
        G = 0
        for w in W2:
            G = gcd(G, w)
        g = 1
        if G:
            fa = pari.factor(G)
            for p, e in zip(fa[0], fa[1]):
                g *= int(p) ** (int(e) // 2)
        self.W = [w // (g * g) for w in W2]
        self.r, self.Lam, self.M, self.c, self.g = r, Lam, M, c, g
        Wv = pari('W')
        self.f = pari(1)
        for w in self.W:
            self.f = self.f * (Wv - w)

    def e_to_W(self, e):
        """W-coordinate of the point with abscissa e (None for e = r_6 -> infinity)."""
        e = F(e)
        if self.n == 6:
            if e == self.r[5]:
                return None
            W0 = self.Lam / (e - self.r[5])
        else:
            W0 = self.Lam * e
        return (W0 * self.M * self.M - self.c) / (self.g * self.g)

    def check_point(self, e, y):
        """y^2 = prod(1+x_i e)  ->  verify f(W) is a rational square."""
        Wp = self.e_to_W(e)
        val = 1
        for w in self.W:
            val *= (Wp - w)
        return val >= 0 and pari.issquare(pari(f'{val.numerator}/{val.denominator}'))


# ---------------------------------------------------------------- local square classes
def qclass_bits(q, p):
    """Bits of the class of nonzero rational q in Q_p*/Q_p*^2 (p prime or 0 for R)."""
    q = F(q)
    if p == 0:
        return [1 if q < 0 else 0]
    n, d = q.numerator, q.denominator
    v = 0
    while n % p == 0:
        n //= p; v += 1
    while d % p == 0:
        d //= p; v -= 1
    u = n * d  # same class as n/d
    if p == 2:
        u8 = u % 8
        return [v & 1, 1 if u8 % 4 == 3 else 0, 1 if u8 in (3, 5) else 0]
    return [v & 1, 1 if pari.kronecker(u % p, p) == -1 else 0]


def padic_bits(z, p):
    """Bits of a nonzero t_PADIC z (needs enough precision)."""
    v = int(pari.valuation(z, p))
    u = z / pari(p) ** v
    if p == 2:
        if pari.padicprec(u, 2) < 3:
            raise ValueError('precision')
        u8 = int(pari.lift(u)) % 8
        return [v & 1, 1 if u8 % 4 == 3 else 0, 1 if u8 in (3, 5) else 0]
    if pari.padicprec(u, p) < 1:
        raise ValueError('precision')
    return [v & 1, 1 if pari.kronecker(int(pari.lift(u)) % p, p) == -1 else 0]


def is_local_square(q, p):
    if q == 0:
        return True
    b = qclass_bits(q, p)
    return not any(b)


# ---------------------------------------------------------------- F2 linear algebra on int bitmasks
def vec(bitlists):
    v = 0; k = 0
    for bl in bitlists:
        for b in bl:
            if b:
                v |= 1 << k
            k += 1
    return v


class Span:
    def __init__(self):
        self.piv = {}  # leading bit -> row

    def reduce(self, v):
        # full reduction (canonical, linear): clear every pivot bit, highest first
        for h in sorted(self.piv, reverse=True):
            if (v >> h) & 1:
                v ^= self.piv[h]
        return v

    def add(self, v):
        v = self.reduce(v)
        if v:
            self.piv[v.bit_length() - 1] = v
            return True
        return False

    def dim(self):
        return len(self.piv)

    def basis(self):
        return list(self.piv.values())


def kernel(rows, n):
    """Kernel of the linear map F2^n -> F2^m given by m row bitmasks (each row: bitmask over n)."""
    # Gaussian elimination: columns are variables
    piv_rows = []
    piv_cols = []
    rows = [r for r in rows if r]
    R = []
    for r in rows:
        for pr, pc in zip(R, piv_cols):
            if (r >> pc) & 1:
                r ^= pr
        if r:
            pc = r.bit_length() - 1
            # eliminate pc from existing rows
            for k in range(len(R)):
                if (R[k] >> pc) & 1:
                    R[k] ^= r
            R.append(r); piv_cols.append(pc)
    free = [c for c in range(n) if c not in set(piv_cols)]
    basis = []
    for fcol in free:
        v = 1 << fcol
        for r, pc in zip(R, piv_cols):
            if (r >> fcol) & 1:
                v |= 1 << pc
        basis.append(v)
    return basis


# ---------------------------------------------------------------- the descent
def delta_point(W, Wq):
    """Global delta of P - oo for rational W-coordinate Wq (handles Weierstrass)."""
    out = []
    for i, w in enumerate(W):
        if Wq == w:
            pr = 1
            for j, w2 in enumerate(W):
                if j != i:
                    pr *= (w - w2)
            out.append(F(pr))
        else:
            out.append(F(Wq) - w)
    return out


def local_image(m, p, target, rng, max_tries=4000, verify=0):
    W = m.W
    sp = Span()
    gens = []

    def addq(vals):
        v = vec([qclass_bits(q, p) for q in vals])
        if sp.add(v):
            gens.append(v)

    for w in W:
        addq(delta_point(W, w))
    if p == 0:
        ws = sorted(W)
        for a, b in ((ws[0], ws[1]), (ws[2], ws[3])):
            addq(delta_point(W, F(a + b, 2)))
        addq(delta_point(W, ws[-1] + 1))
        return sp, sp.dim() >= target
    def vp(n):
        k = 0
        while n and n % p == 0:
            n //= p; k += 1
        return k
    maxv = max(vp(W[i] - W[j]) for i, j in combinations(range(5), 2))
    tries = 0
    while sp.dim() < target and tries < max_tries:
        tries += 1
        k = rng.randint(-3, maxv + 6)
        base = rng.choice(W + [0])
        u = rng.randint(1, max(p ** 3 * 8, 256))
        Wq = F(base) + F(p) ** k * u
        val = 1
        for w in W:
            val *= (Wq - w)
        if val == 0 or not is_local_square(val, p):
            continue
        addq(delta_point(W, Wq))
    if sp.dim() >= target and verify:
        extra = 0; tries = 0
        while extra < verify and tries < 50 * verify:
            tries += 1
            k = rng.randint(-3, maxv + 6)
            Wq = F(rng.choice(W + [0])) + F(p) ** k * rng.randint(1, max(p ** 3 * 8, 256))
            val = 1
            for w in W:
                val *= (Wq - w)
            if val == 0 or not is_local_square(val, p):
                continue
            extra += 1
            if sp.reduce(vec([qclass_bits(q, p) for q in delta_point(W, Wq)])):
                raise RuntimeError(f'local image overflow at p={p}')
    tries2 = 0
    prec = max(40, 2 * maxv + 20)
    Wv = pari('W')
    while sp.dim() < target and tries2 < 400:
        tries2 += 1
        k = rng.randint(-2, 4)
        al = F(rng.randint(-p ** 2, p ** 2)) * F(p) ** rng.randint(-1, 3)
        be = F(rng.randint(-p ** 3, p ** 3)) * F(p) ** k
        vpol = pari(f'{al.numerator}/{al.denominator}') * Wv + pari(f'{be.numerator}/{be.denominator}')
        h = m.f - vpol ** 2
        try:
            fa = pari.factorpadic(h, p, prec)
        except Exception:
            continue
        lc = pari.pollead(h)
        for gfac in fa[0]:
            d = int(pari.poldegree(gfac))
            gm = gfac / pari.pollead(gfac)
            try:
                vals = []
                for w in W:
                    z = pari.subst(gm, 'W', w)
                    if pari.valuation(z, p) > prec - 6:
                        raise ValueError('near root')
                    vals.append(z * (-1) ** d)
                v = vec([padic_bits(z, p) for z in vals])
            except (ValueError, cypari2.PariError):
                continue
            if sp.add(v):
                gens.append(v)
    return sp, sp.dim() >= target


def primes_of(xs, timeout_each=None):
    nums = set()
    for x in xs:
        nums.add(abs(x.numerator)); nums.add(x.denominator)
    for x, y in combinations(xs, 2):
        nums.add(abs(x.numerator * y.denominator - y.numerator * x.denominator))
    ps = {2}
    for n in nums:
        if n > 1:
            fa = pari.factor(n)
            for p in fa[0]:
                ps.add(int(p))
    return sorted(ps)


def selmer(xs, extra_e=(), seed=1, inf=5, want_basis=False):
    xs = [F(x) for x in xs]
    rng = random.Random(seed)
    m = Model(xs, inf=inf)
    W = m.W
    cand = primes_of(xs)
    S = [p for p in cand if p == 2 or any((W[i] - W[j]) % p == 0 for i, j in combinations(range(5), 2))]
    gensQ = [-1] + S
    nS = len(gensQ)
    n = 4 * nS                      # variables: d_1..d_4 exponent vectors; d_5 = d_1 d_2 d_3 d_4
    rows = []
    complete = True
    incomplete_at = []
    for p in S + [0]:
        target = 2 if p == 0 else (6 if p == 2 else 4)
        mb = 1 if p == 0 else (3 if p == 2 else 2)
        sp, ok = local_image(m, p, target, rng, verify=20)
        if not ok:
            complete = False; incomplete_at.append(p)
        # annihilator of local image inside F2^{5*mb}
        B = sp.basis()
        ann = kernel(B, 5 * mb)    # vectors a with <a, b> = 0 for all b in B (kernel of B as rows)
        # local class bits of each global generator
        gb = [qclass_bits(g, p) for g in gensQ]
        # build for each annihilator vector a a row over the n variables
        for a in ann:
            row = 0
            for i in range(4):
                for k in range(nS):
                    # variable (i,k): contributes generator k to coordinate i and coordinate 5
                    val = 0
                    for coord in (i, 4):
                        for bi in range(mb):
                            if gb[k][bi] and (a >> (coord * mb + bi)) & 1:
                                val ^= 1
                    if val:
                        row |= 1 << (i * nS + k)
            rows.append(row)
    ker = kernel(rows, n)
    dimSel = len(ker)
    # known points: J[2], D0 (e=0), extra e's
    def gvec(vals):
        bits = []
        for q in vals[:4]:
            # exponent vector over gensQ of the squarefree class
            sq = int(pari.core(q.numerator * q.denominator))
            bits.append([1 if sq < 0 else 0] + [1 if abs(sq) % p == 0 else 0 for p in S])
            rest = abs(sq)
            for p in S:
                if rest % p == 0:
                    rest //= p
            if rest != 1:
                raise ValueError('class outside Q(S,2)')
        return vec(bits)
    known = Span()
    for w in W:
        known.add(gvec(delta_point(W, w)))
    tors_dim = known.dim()
    W0 = m.e_to_W(0)
    d0 = gvec(delta_point(W, W0))
    known.add(d0)
    d0_indep = known.dim() > tors_dim
    for e in extra_e:
        We = m.e_to_W(e)
        if We is None:
            continue
        try:
            known.add(gvec(delta_point(W, We)))
        except ValueError:
            pass
    # sanity: known classes lie in Selmer
    kspan = Span()
    for v in ker:
        kspan.add(v)
    in_sel = all(kspan.reduce(v) == 0 for v in known.basis())
    if want_basis:
        return {'S': S, 'gensQ': gensQ, 'ker': ker, 'known': known.basis(), 'd0': d0, 'model': m,
                'tors': [gvec(delta_point(W, w)) for w in W], 'bound': dimSel - 4, 'complete': complete}
    return {'S': S, 'dimSel': dimSel, 'bound': dimSel - 4, 'lower': known.dim() - 4,
            'complete': complete, 'incomplete_at': incomplete_at, 'd0_indep': d0_indep,
            'known_in_sel': in_sel, 'tors_dim': tors_dim}


if __name__ == '__main__':
    import json, time
    xs = [F(x) for x in sys.argv[1:7]]
    t = time.time()
    print(json.dumps(selmer(xs)), round(time.time() - t, 2))
