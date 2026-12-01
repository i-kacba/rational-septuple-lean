"""Exact certificates for the mixed square classes and the fixed product specialization."""
import argparse
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def square(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator


def cos(u):
    return (u*u-1)/(u*u+1)


def d(u):
    return (1+u*u)/2


def residue_report():
    p = 79
    squares = {i*i % p for i in range(1, p)}
    red = lambda q: q.numerator * pow(q.denominator, -1, p) % p
    axis, *us = map(F, (2, 15, 19, 24))
    s, k = -cos(axis), 2*axis/(1+axis*axis)
    tau = s/k
    xs = [(s+cos(u))/k for u in us]
    slopes = [tau, *xs, *((tau-x)/(1+tau*x) for x in xs)]
    assert len(set(map(red, slopes))) == 7 and all(map(red, slopes))
    assert all(red(1+x*y) in squares for x,y in combinations(slopes, 2))
    assert red(d(axis)) in squares
    for representatives in product(*[(u, axis/u) for u in us]):
        labels = (axis, *representatives)
        assert any(red((u*u+v*v)/2) not in squares for u,v in combinations(labels, 2))
    print("mod 79 slopes", list(map(red, slopes)), "d", [red(d(q)) for q in [axis, *us]])
    p = 71
    a, b, c = 13, 23, 35
    squares = {i*i % p for i in range(1, p)}
    signed = [a,-a,b,-b,c,-c]
    assert len({q % p for q in signed}) == 6
    assert all((1+x*y) % p in squares for x,y in combinations(signed, 2))
    js = [(1+a*y+y*z+z*a) % p for y,z in product((b,-b), (c,-c))]
    assert all(j and j not in squares for j in js)
    print("mod 71 signed sextuple matching residues", js)


def number_field_report():
    a,b,t = F(8700, 8989), F(10504, 12905), F(18962874, 24618245)
    w = (a+b)/(1+a*b)
    labels = (F(1), F(133,17), F(153,49), F(171,7))
    assert list(map(cos, labels)) == [0,a,b,w]
    assert all(square((u*u+v*v)/(2*d(u)*d(v))) for u,v in combinations(labels, 2))
    assert not square(d(labels[1]))
    assert all(square(1+u*t) for u in (a,-a,b,-b))

    A, H = 246467396540149, 83752089121
    assert square((1-t*t)/A) and square((1-w*t)/H)
    assert not any(square(F(q)) for q in (A,H,A*H))
    l = (t-w)/(1-t*w)
    delta = 1-l*l
    assert square(delta/A)
    # The actual seven slopes are the following rationals divided by sqrt(delta).
    scaled = [l, *(l+x for x in (a,b,w)), *(-delta*x/(1+l*x) for x in (a,b,w))]
    assert len(set(scaled)) == 7 and all(scaled)
    radicands = [1+x*y/delta for x,y in combinations(scaled, 2)]
    counts = {c: sum(square(r/c) for r in radicands) for c in (H, A*H)}
    assert sum(counts.values()) == 21

    # At the odd prime 89 both extension generators are units, hence the field
    # is unramified. An odd valuation distinguishes the first orbit from the axis.
    def v89(q):
        v = 0
        while q.numerator % 89 == 0:
            q /= 89
            v += 1
        while q.denominator % 89 == 0:
            q *= 89
            v -= 1
        return v

    assert A % 89 and H % 89
    l2 = (1+l)/(1-l)  # lambda squared
    axis_d = (1+l2)/2
    u2 = l2*labels[1]**2
    orbit_d = ((1+u2)/2, (1+l2/u2)/2)
    assert v89(axis_d) % 2 == 0 and all(v89(q) % 2 == 1 for q in orbit_d)
    for o in (u2, l2/u2):
        assert v89((l2+o)/2) % 2 == 1
    print("rational twisted clique", *labels)
    print("biquadratic example", "A", A, "H", H, "l", l, "radicand counts", counts)


def scale_fibre(height):
    from cypari2 import Pari
    p = Pari()
    x = p("x")
    a, b = F(8700, 8989), F(10504, 12905)
    f = (1-x*x)*(a.denominator**2-a.numerator**2*x*x)*(b.denominator**2-b.numerator**2*x*x)
    pts = p.hyperellratpoints(f, height)
    print("signed product quotient", height, "points", len(pts), "abscissas", sorted({str(q[0]) for q in pts}))
    for b0 in (b, -b):
        w = (a+b0)/(1+a*b0)
        f = 1-x*x
        for q in (a,b0,w):
            f *= q.denominator*(q.denominator-q.numerator*x)
        pts = p.hyperellratpoints(f, height)
        candidates = {F(str(q[0])) for q in pts}
        admitted = sorted(z for z in candidates if abs(z)<1 and all(square(1-z*v) for v in (z,a,b0,w)))
        print("twisted clique quotient", height, "b", b0, "points", len(pts), "admitted", *admitted)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--height", type=int)
    args = parser.parse_args()
    residue_report()
    number_field_report()
    if args.height:
        scale_fibre(args.height)
