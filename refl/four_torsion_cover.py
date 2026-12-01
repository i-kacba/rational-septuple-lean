"""Replay the elliptic double cover of factor a14f69d834d85649 over Q."""
import json
from pathlib import Path

from cypari2 import Pari

pari = Pari()
x, y, t = map(pari, ("x", "y", "t"))
equation = x**3 - 3*x*y - y*(y - 8)
factor_id = "a14f69d834d85649"


def inverse_invariant():
    """Recover u in Q(E) by inverting the stored quotient map x = 4N(u,r)/D(r)."""
    elliptic = json.loads(Path("four_elliptic.json").read_text())
    quotient = json.loads(Path("four_quotient.json").read_text())[factor_id]
    # The stored cubic uses k for the invariant u. Here PARI first uses x,y for u,r.
    def polynomial(source):
        return pari(source.replace("k", "x").replace("r", "y"))

    cubic = polynomial(quotient["F"])
    image = 4 * pari.Mod(polynomial(elliptic["N"]), cubic) / polynomial(elliptic["D"])
    basis = [pari(1), image.lift(), (image**2).lift()]
    matrix = pari.matrix(3, 3, [b.polcoef(i, x) for i in range(3) for b in basis])
    coeff = matrix.matsolve(pari.Col([0, 1, 0]))
    assert sum(c * image**i for i, c in enumerate(coeff)) == pari.Mod(x, cubic)

    # Now x,y are Weierstrass coordinates and r is a rational function of y.
    r = (y + 8) / (16 - y)
    u = pari.Mod(sum(c.subst(y, r) * x**i for i, c in enumerate(coeff)), equation)
    assert evaluate_in_field(cubic, u, r) == 0
    assert evaluate_in_field(image, u, r) == pari.Mod(x, equation)
    q_over_p = (2*r - 1) / ((r - 1)**2 * (r**2 - 1))
    return u, q_over_p


def radicand(X):
    return 4*X**3 - 15*X**2 - 96*X + 256


def multiplier(X, Y):
    a = -3*X**7 - 4*X**6 + 36*X**5 + 1024*X**3 + 49152*X - 65536
    b = X**6 + 9*X**5 - 24*X**4 - 364*X**3 + 288*X**2 + 3072*X + 16384
    return X*(a + b*Y) / (16*(X - 8)**2 * (X - 2)**4 * (X + 4)**3)


def local_coordinates(point, precision):
    """Newton expansions at a smooth point, including O with parameter t = -x/y."""
    error = pari(f"O(t^{precision})")
    if len(point) == 1:
        v = t**3 + error  # v = -1/y, (1-3t)v + 8v^2 = t^3
        for _ in range(precision.bit_length()):
            v -= ((1 - 3*t)*v + 8*v*v - t**3) / (1 - 3*t + 16*v)
        return t/v, -1/v, "-x/y"

    a, b = point
    if 3*a*a - 3*b:
        X, Y = a + error, b + t + error
        for _ in range(precision.bit_length()):
            X -= (X**3 - 3*X*Y - Y*(Y - 8)) / (3*X*X - 3*Y)
        return X, Y, "y-y(P)"

    assert 8 - 3*a - 2*b
    X, Y = a + t + error, b + error
    for _ in range(precision.bit_length()):
        Y -= (X**3 - 3*X*Y - Y*(Y - 8)) / (8 - 3*X - 2*Y)
    return X, Y, "x-x(P)"


def evaluate_in_field(element, X, Y):
    f = element.lift()
    return sum(f.polcoef(i, x).subst(y, Y) * X**i for i in range(int(f.poldegree(x)) + 1))


def projective_limit(series):
    assert series.serprec(t) > 0
    if series.valuation(t) < 0:
        return "infinity"
    return str(series.polcoef(0, t))


def torsion_fibres(points, u, s, precision):
    fibres = []
    for j, point in enumerate(points):
        X, Y, parameter = local_coordinates(point, precision)
        U = evaluate_in_field(u, X, Y)
        S = evaluate_in_field(s, X, Y)
        f = radicand(X)
        square_root = f.sqrt()
        coordinate = "w" if j else "t^3*w"
        signed_unit = square_root if j else t**3 * square_root
        root = signed_unit.polcoef(0, t)
        assert root**2 == (radicand(point[0]) if j else 4) and root > 0
        delta = S**2 * f
        order = int(delta.valuation(t))
        leading = delta.polcoef(order, t)
        assert order % 2 == 0 and leading and leading.issquare()
        r = projective_limit((Y + 8) / (16 - Y))
        k_values = [projective_limit((U + sign*S*square_root)/2) for sign in (-1, 1)]
        assert all(k in {"0", "1", "infinity"} for k in k_values)
        fibres.append(dict(multiple=j, E_point=str(point), r=r, parameter=parameter,
                           delta_order=order, delta_leading=str(leading), coordinate=coordinate,
                           positive_root=str(root), k_at_negative_and_positive_root=k_values))
    return fibres


def main():
    u, q_over_p = inverse_invariant()
    abscissa = pari.Mod(x, equation)
    s = multiplier(abscissa, y)
    assert u**2 - 4*q_over_p == s**2 * radicand(abscissa)

    f = radicand(x)
    g = 4*x**3 + (3*x - 8)**2  # (2y+3x-8)^2 on E
    disc = f.poldisc()
    resultant = f.polresultant(g, x)
    branch_y = f.polresultant(equation, x)
    assert disc and resultant and branch_y.poldegree(y) == 6 and branch_y.polisirreducible()

    E = pari.ellinit([3, 0, -8, 0, 0])
    rank, torsion = E.ellrank(), E.elltors()
    assert rank[0] == rank[1] == 0 and torsion[0] == 9
    P = pari([2, 4])
    assert E.ellorder(P) == 9
    points = [E.ellmul(P, j) for j in range(9)]
    fibres = torsion_fibres(points, u, s, 40)
    assert fibres == torsion_fibres(points, u, s, 56)
    double_image = {str(E.ellmul(Q, 2)) for Q in points}
    assert double_image == set(map(str, points))

    output = dict(row="0,565,605,607", factor=factor_id, E="y^2+3*x*y-8*y=x^3",
                  ellrank=str(rank), elltors=str(torsion), generator=str(P),
                  lift_model="w^2 = " + str(f), square_factor=str(multiplier(x, y)),
                  discriminant_f=str(disc), resultant_f_g=str(resultant),
                  branch_y=str(branch_y), geometric_branch_points=6, genus=4,
                  rational_points_on_normalization=2*len(fibres), ordinary_points=0,
                  fibres=fibres)
    Path("four_torsion_cover.json").write_text(json.dumps(output, indent=2) + "\n")
    print(f"rank bounds {rank[:2]}, torsion order {torsion[0]}, six branch points, "
          f"{2*len(fibres)} rational normalization points, all boundary")


if __name__ == "__main__":
    main()
