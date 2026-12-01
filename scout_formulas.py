"""Machine-usable constructions of rational Diophantine tuples, collected by the scout report.

Every family/function returns a list of Fractions. `check(tuple)` returns the list of
failing pairs (empty == rational Diophantine tuple; zero radicand counts as square).
Run:  python3 -I scout_formulas.py   (self-test of every formula below)
Sources are cited in scout_report.md.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations


def is_sq(q):
    q = F(q)
    if q < 0:
        return False
    n, d = q.numerator, q.denominator
    return isqrt(n) ** 2 == n and isqrt(d) ** 2 == d


def check(xs):
    """Pairs (i,j) with xs[i]*xs[j]+1 not a rational square."""
    return [(i, j) for i, j in combinations(range(len(xs)), 2) if not is_sq(xs[i] * xs[j] + 1)]


def sqrtq(q):
    q = F(q)
    return F(isqrt(q.numerator), isqrt(q.denominator))


# --- classical extensions -------------------------------------------------------------
def regular_fourths(a, b, c):
    """AHS / Arkin-Hoggatt-Strauss: d_pm = a+b+c+2abc +- 2rst (needs {a,b,c} Diophantine)."""
    r, s, t = sqrtq(a * b + 1), sqrtq(a * c + 1), sqrtq(b * c + 1)
    base = a + b + c + 2 * a * b * c
    return base + 2 * r * s * t, base - 2 * r * s * t


def regular_fifths(a, b, c, d):
    """Dujella 1997: e = ((a+b+c+d)(abcd+1)+2(abc+abd+acd+bcd) +- 2*prod r_ij)/(abcd-1)^2."""
    P = 1
    for x, y in combinations((a, b, c, d), 2):
        P *= sqrtq(x * y + 1)
    m = a * b * c * d
    num = (a + b + c + d) * (m + 1) + 2 * (a * b * c + a * b * d + a * c * d + b * c * d)
    return (num + 2 * P) / (m - 1) ** 2, (num - 2 * P) / (m - 1) ** 2


def R4(a, b, c, d):
    """Regular quadruple iff R4 == 0."""
    return (a + b - c - d) ** 2 - 4 * (a * b + 1) * (c * d + 1)


def R5(a, b, c, d, e):
    """Regular quintuple iff R5 == 0 (symmetric in all five)."""
    return (a * b * c * d * e + 2 * a * b * c + a + b + c - d - e) ** 2 - 4 * (a * b + 1) * (a * c + 1) * (b * c + 1) * (d * e + 1)


def esym(xs, k):
    s = 0
    for c in combinations(xs, k):
        p = 1
        for x in c:
            p *= x
        s += p
    return s


def P6(xs):
    """Gibbs 'regular sextuple' polynomial (form from Kazalicki, appendix B of rStation paper 125)."""
    s1, s2, s4, s5, s6 = (esym(xs, k) for k in (1, 2, 4, 5, 6))
    return (s1 - s5) ** 2 - 4 * (1 + s6) * (1 + s2 + s4 + s6)


# --- sextuple families ---------------------------------------------------------------
def dkms(t):
    """Dujella-Kazalicki-Mikic-Szikszai 2017 (IMRN), one explicit member ([3]P, [3]P +- S)."""
    t = F(t)
    a = 18 * t * (t ** 2 - 1) / ((t ** 2 - 6 * t + 1) * (t ** 2 + 6 * t + 1))
    b = (t - 1) * (t ** 2 + 6 * t + 1) ** 2 / (6 * t * (t + 1) * (t ** 2 - 6 * t + 1))
    c = (t + 1) * (t ** 2 - 6 * t + 1) ** 2 / (6 * t * (t - 1) * (t ** 2 + 6 * t + 1))
    d1 = (6 * (t + 1) * (t - 1) * (t ** 2 + 6 * t + 1) * (t ** 2 - 6 * t + 1)
          * (8 * t ** 6 + 27 * t ** 5 + 24 * t ** 4 - 54 * t ** 3 + 24 * t ** 2 + 27 * t + 8)
          * (8 * t ** 6 - 27 * t ** 5 + 24 * t ** 4 + 54 * t ** 3 + 24 * t ** 2 - 27 * t + 8)
          * (t ** 8 + 22 * t ** 6 - 174 * t ** 4 + 22 * t ** 2 + 1))
    d2 = t * (37 * t ** 12 - 885 * t ** 10 + 9735 * t ** 8 - 13678 * t ** 6 + 9735 * t ** 4 - 885 * t ** 2 + 37) ** 2
    e1 = (-2 * t * (4 * t ** 6 - 111 * t ** 4 + 18 * t ** 2 + 25)
          * (3 * t ** 7 + 14 * t ** 6 - 42 * t ** 5 + 30 * t ** 4 + 51 * t ** 3 + 18 * t ** 2 - 12 * t + 2)
          * (3 * t ** 7 - 14 * t ** 6 - 42 * t ** 5 - 30 * t ** 4 + 51 * t ** 3 - 18 * t ** 2 - 12 * t - 2)
          * (t ** 2 + 3 * t - 2) * (t ** 2 - 3 * t - 2) * (2 * t ** 2 + 3 * t - 1) * (2 * t ** 2 - 3 * t - 1)
          * (t ** 2 + 7) * (7 * t ** 2 + 1))
    e2 = (3 * (t + 1) * (t ** 2 - 6 * t + 1) * (t - 1) * (t ** 2 + 6 * t + 1)
          * (16 * t ** 14 + 141 * t ** 12 - 1500 * t ** 10 + 7586 * t ** 8 - 2724 * t ** 6 + 165 * t ** 4 + 424 * t ** 2 - 12) ** 2)
    f1 = (2 * t * (25 * t ** 6 + 18 * t ** 4 - 111 * t ** 2 + 4)
          * (2 * t ** 7 - 12 * t ** 6 + 18 * t ** 5 + 51 * t ** 4 + 30 * t ** 3 - 42 * t ** 2 + 14 * t + 3)
          * (2 * t ** 7 + 12 * t ** 6 + 18 * t ** 5 - 51 * t ** 4 + 30 * t ** 3 + 42 * t ** 2 + 14 * t - 3)
          * (2 * t ** 2 + 3 * t - 1) * (2 * t ** 2 - 3 * t - 1) * (t ** 2 - 3 * t - 2) * (t ** 2 + 3 * t - 2)
          * (t ** 2 + 7) * (7 * t ** 2 + 1))
    f2 = (3 * (t + 1) * (t ** 2 - 6 * t + 1) * (t - 1) * (t ** 2 + 6 * t + 1)
          * (12 * t ** 14 - 424 * t ** 12 - 165 * t ** 10 + 2724 * t ** 8 - 7586 * t ** 6 + 1500 * t ** 4 - 141 * t ** 2 - 16) ** 2)
    return [a, b, c, d1 / d2, e1 / e2, f1 / f2]


def dkms_extend(a, b, c, x):
    """DKMS mechanism: if {a,b,c} has S'=[1,rst] of order 3 on y^2=(X+ab)(X+ac)(X+bc) and x
    extends {a,b,c} (x = x(T)/abc with T in P'+2E), then {a,b,c, x(T-S)/abc, x(T)/abc, x(T+S)/abc}
    is a sextuple. Here: given x, return the two S-translates (= regular fifths of {a,b,c,x})."""
    return regular_fifths(a, b, c, x)


def piezas(t):
    """Piezas 2016 one-parameter sextuple (Dujella ratio.html)."""
    t = F(t)
    a = (t ** 2 - 2 * t - 1) * (t ** 2 + 2 * t + 3) * (3 * t ** 2 - 2 * t + 1) / (4 * t * (t ** 2 - 1) * (t ** 2 + 2 * t - 1))
    b = 4 * t * (t ** 2 - 1) * (t ** 2 - 2 * t - 1) / (t ** 2 + 2 * t - 1) ** 3
    c = 4 * t * (t ** 2 - 1) * (t ** 2 + 2 * t - 1) / (t ** 2 - 2 * t - 1) ** 3
    d = (t ** 2 + 2 * t - 1) * (t ** 2 - 2 * t + 3) * (3 * t ** 2 + 2 * t + 1) / (4 * t * (t ** 2 - 1) * (t ** 2 - 2 * t - 1))
    e = (-t ** 5 + 14 * t ** 3 - t) / (t ** 6 - 7 * t ** 4 + 7 * t ** 2 - 1)
    f = (3 * t ** 6 - 13 * t ** 4 + 13 * t ** 2 - 3) / (4 * t * (t ** 4 - 6 * t ** 2 + 1))
    return [a, b, c, d, e, f]


def piezas_criterion_extend(a, b, c, d):
    """Piezas/Dujella-Kazalicki Prop.1: if (abcd-3)^2 == 4(ab+cd+3) then {a,b,c,d,x1,x2}
    (x1,x2 = regular fifths) is a sextuple (when x1*x2 != 0)."""
    assert (a * b * c * d - 3) ** 2 == 4 * (a * b + c * d + 3)
    return [a, b, c, d, *regular_fifths(a, b, c, d)]


def lasic_triple(t1, t2, t3):
    """Lasic symmetric parametrization of all rational Diophantine triples."""
    t1, t2, t3 = F(t1), F(t2), F(t3)
    den = (t1 * t2 * t3 - 1) * (t1 * t2 * t3 + 1)
    return [2 * t1 * (1 + t1 * t2 * (1 + t2 * t3)) / den,
            2 * t2 * (1 + t2 * t3 * (1 + t3 * t1)) / den,
            2 * t3 * (1 + t3 * t1 * (1 + t1 * t2)) / den]


# --- almost septuples: Croatian olive (Lasic & Claude, rStation paper 125) -------------
def croatian_olive(k):
    """Seven rationals; for k with f(k)=k^4-2k^3+12k^2-96k+128 a square, 20/21 conditions hold
    (all except pair (x6,x7)). Septuple iff also Phi(k) square; paper 128 proves never."""
    k = F(k)
    g = k ** 3 - 4 * k ** 2 - 16 * k + 32
    x1 = -k ** 2 * (3 * k - 4) ** 2 / ((k ** 2 - 4) * g)
    x3 = (k ** 6 - 2 * k ** 5 - 36 * k ** 4 + 64 * k ** 3 + 192 * k ** 2 - 640 * k + 512) / (4 * k ** 2 * (k ** 2 - 4) * (3 * k - 4))
    x7 = (k ** 2 - 4) * (k ** 3 - 12 * k ** 2 - 64 * k + 128) / (4 * (3 * k - 4) * g)
    x2 = -(k - 4) * (3 * k - 4) ** 2 * (k ** 3 + 2 * k ** 2 + 4 * k - 16) / (k ** 2 * (k ** 2 - 4) * g)
    q = (k ** 10 - 16 * k ** 8 + 64 * k ** 7 - 320 * k ** 6 + 4096 * k ** 4 - 16384 * k ** 3
         + 53248 * k ** 2 - 98304 * k + 65536)
    x4 = k ** 2 * (k ** 2 - 4) * (k - 4) * (k ** 2 + 16) * (k ** 2 + 8 * k - 16) * g / (4 * (3 * k - 4) * q)
    x5 = (k + 2) * (k - 4) * (k ** 2 + 8 * k - 16) * (k ** 4 - 10 * k ** 3 + 28 * k ** 2 - 64 * k + 64) / (4 * k ** 2 * (k - 2) * (3 * k - 4) * g)
    x6 = -32 * (k - 2) ** 2 * (k ** 2 - 4 * k + 8) * (k ** 6 + 4 * k ** 5 + 16 * k ** 4 - 16 * k ** 3 - 384 * k + 512) / (k ** 6 * (k + 2) * (3 * k - 4) * g)
    return [x1, x2, x3, x4, x5, x6, x7]


def olive_k_points(n_max=8):
    """k-values of multiples nG(+T) on Y^2=X^3-23X+78, G=(-1,10), T=(-6,0); k(4X+7)=2X+46-4Y."""
    A = F(-23)

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2 and y1 == -y2:
            return None
        lam = (3 * x1 * x1 + A) / (2 * y1) if P == Q else (y2 - y1) / (x2 - x1)
        x3 = lam * lam - x1 - x2
        return (x3, lam * (x1 - x3) - y1)

    G, T = (F(-1), F(10)), (F(-6), F(0))
    out, P = [], None
    for n in range(1, n_max + 1):
        P = add(P, G)
        for Q in (P, add(P, T)):
            if Q is None or 4 * Q[0] + 7 == 0:
                continue
            out.append((n, Q is not P, (2 * Q[0] + 46 - 4 * Q[1]) / (4 * Q[0] + 7)))
    return out


# --- product -1 ("zero pair") reduction (rStation paper 2, Thm 1 and section 4) ---------
def antipodal_to_square_product(a, xs):
    """n-tuple {a,-1/a,x_1..} (1+a^2 square, a>0)  <->  square-product (n-1)-tuple {1/a, (a x+1)/(a-x)}."""
    return [1 / F(a)] + [(a * x + 1) / (a - x) for x in xs]


def antipodal_neighbor(a, t):
    """Common neighbor x of {a,-1/a} (1+ax, 1-x/a squares) from conic parameter t."""
    a, t = F(a), F(t)
    return 4 * a * t * (1 - t) * (a * a * t + 1) / (1 + a * a * t * t) ** 2


def w_coord(a, x):
    """w(x)=(ax+1)/(1-x/a): x is a common neighbor iff w square and (1+a^2)(a^2+w) square;
    neighbors x,y compatible iff (1+a^2)(a^2+w(x)w(y)) square; {a,-1/a,c,d,e} regular iff w(c)w(d)w(e)=a^4."""
    return (a * x + 1) / (1 - x / a)


# --- data --------------------------------------------------------------------------------
GIBBS_1999 = [  # Gibbs, arXiv math/9902081 (all positive)
    "11/192 35/192 155/27 512/27 1235/48 180873/16",
    "17/448 265/448 2145/448 252 23460/7 2352/7921",
    "9/44 91/132 60/11 44/3 1265/12 4420/3993",
    "3/80 55/16 28/5 1683/80 1680 2220/6889",
    "47/60 287/240 225/64 1463/60 512/15 225/1156",
    "27/1856 2065/5568 116/3 23693/192 12880/87 21420/229709",
    "21/352 237/352 280/33 1573/96 4680/11 398090/236883",
]
MIXED_SIGN_DUJELLA_2009 = [  # Dujella, Proc. Japan Acad. 85 (2009); listed on ratio.html
    "19/12 33/4 52/3 60/2209 -495/24964 595/12",
    "31/84 9/7 49/12 160/21 -455/3468 7200/2023",
    "7/40 -75/56 41/70 -5376/4805 -300288/241115 165/224",
    "27/35 -35/36 1007/1260 -352/315 72765/106276 -5600/4489",
    "-8/17 85/72 -763/1224 18360/11449 4914/8993 332605/496008",
]
SQUARE_DENOM = [  # DKP (JNT 2019) motivating example; Rathbun 2024 pairs sharing a triple
    "75/64 -3325/4096 -12288/15625 123/100 3498523/5107600 698523/5107600",
    "3/4 -12/25 -127500/151321 -2093/2500 72512/70225 -271859133/782320900",
    "3/4 -12/25 -127500/151321 2387/2500 435252/469225 -38178413/37576900",
    "3/4 123/64 963963/222784 -2048/17161 -333333/3182656 265444352/35772361",
    "3/4 123/64 963963/222784 15872/3721 -79373/498436 3434399232/2313706201",
]
# Almost septuples (quintuple Q, two sixth elements u,v; fails only u*v+1). Gibbs 2016 + DKP 2018.
ALMOST_SEPTUPLES = [
    ("243/560 1147/5040 1100/63 7820/567 95/112", "38269/6480", "196/45"),
    ("7657/420 480/91 441/260 425/1092 191840/273", "13/105", "43953/39605"),
    ("518/45 7344/185 4004/1665 25900/690561 216/185", "100/333", "166600/37"),
    ("-8415/2366 1575/6728 -256/105 943/3360 1085/4056", "-531/280", "-242515/80736"),
    ("-7119/9280 -1131/1280 164/145 1925/1856 2100/24389", "-18444/22445", "1532244/1584845"),
    ("13/3 2223/3136 4048/1911 4851/832 7696/147", "-47/2496", "23616/148837"),
    ("-629/3828 108/319 1276/243 2457/1276 15776/3993", "-13156/73167", "102641/28188"),
    ("15200/59643 -21413/13824 -27375/8192 -424/675 3441/12800", "-46008/16129", "-3198/1225"),
    ("154275/2376416 1617/2720 -1950/1309 2737/5280 13144/19635", "-55352/37905", "-18176/19635"),
    ("215061/322580 15200/24843 493/1140 -960/931 -9295/11172", "-23904/16055", "31119/64220"),
    ("-2255/13524 24480/12397 14773/3381 272320/195657 207/44", "-589/3036", "1047179/1606044"),
    ("-91/180 3895/4032 512/315 -2135/3844 -1053/2240", "9855/5488", "68425/46656"),
    ("7084/765 15903/2380 833/180 260/119 -1548/14875", "-10115/191844", "109395/221788"),
    ("8075/1452 544/135 475/204 189/340 -10597664/64708935", "-37/255", "-1357/30855"),
    ("-119/864 -62/459 77112/52441 2849/1632 697/96", "232/51", "20736/2873"),
    ("14212/15435 6768/665 2392/5985 2044/95 270/133", "146300/31329", "26600/114921"),
    ("3/70 51987/280 12103/4320 2560/1701 134589/1024000", "3025715/864", "105/8"),
    ("19908/65 6204/455 2275/192 1300/7581 3536/5145", "48351/29120", "34397/87360"),
]


def parse(s):
    return [F(x) for x in s.split()]


if __name__ == "__main__":
    for s in GIBBS_1999 + MIXED_SIGN_DUJELLA_2009 + SQUARE_DENOM:
        assert check(parse(s)) == [], s
    for t in (6, 2, F(3, 2), 7):
        xs = dkms(t)
        assert len(set(xs)) == 6 and check(xs) == [], t
    for t in (F(5, 2), 4, 5):  # note: t=2,3,1/3 give a repeated entry (pseudo-sextuple)
        xs = piezas(t)
        assert len(set(xs)) == 6 and check(xs) == [], t
    assert check(lasic_triple(2, 3, 5)) == []
    for q, u, v in ALMOST_SEPTUPLES:
        xs = parse(q) + [F(u), F(v)]
        assert check(xs) == [(5, 6)], (q, check(xs))
    n_ok = 0
    for n, plusT, k in olive_k_points(4):
        try:
            xs = croatian_olive(k)
        except ZeroDivisionError:
            continue
        if len(set(xs)) == 7 and 0 not in xs:
            assert check(xs) == [(5, 6)], (n, plusT, k, check(xs))
            n_ok += 1
    assert n_ok >= 2
    # product -1 machinery
    a = F(3, 4)  # 1+a^2 = 25/16 square
    for t in (F(1, 3), F(2, 5), F(-1, 2)):
        x = antipodal_neighbor(a, t)
        assert check([a, -1 / a, x]) == []
    print("all formula self-tests passed; olive points checked:", n_ok)
