"""Finite-field enumeration of S.

Coordinates on the Piezas board B (pairing ad|bc):
  r (Piezas root, ad = r^2-1), s = r/(r-1), q = bc = (2r-1)/(r-1)^2, M = abcd,
  U = ac, a free, V = ab = a^2 q / U, b = V/a, c = U/a, d = p/a.
Square conditions: 1+U, 1+M/U, 1+V, 1+M/V.  R = r s W1 T1 W2 T2 is the product of the six roots.
e,f = (N -+ 2R)/(M-1)^2, x = (sum of fifths of abce) - d, closure G = R5(b,d,e,f,x).
"""
import numpy as np


class FF:
    def __init__(self, p):
        self.p = p
        P = p
        sq = np.full(P, -1, dtype=np.int64)
        for y in range(P):
            v = y * y % P
            if sq[v] < 0 or y < sq[v]:
                sq[v] = y
        self.sqrt = sq            # -1 for non-squares
        self.inv = np.array([0] + [pow(i, P - 2, P) for i in range(1, P)], dtype=np.int64)

    def m(self, *xs):
        out = xs[0] % self.p
        for x in xs[1:]:
            out = out * (x % self.p) % self.p
        return out

    def div(self, x, y):
        return x % self.p * self.inv[y % self.p] % self.p


def esym(vals, k, p):
    """elementary symmetric functions of a list of numpy arrays (mod p)"""
    n = len(vals)
    E = [np.ones_like(vals[0])] + [np.zeros_like(vals[0]) for _ in range(n)]
    for v in vals:
        for j in range(n, 0, -1):
            E[j] = (E[j] + E[j - 1] * v) % p
    return E[k]


def R5(vals, p):
    e1, e2, e4, e5 = (esym(vals, k, p) for k in (1, 2, 4, 5))
    t = (e1 - e5) % p
    return (t * t - 4 * (1 + e2 + e4)) % p


def fifth_sum(vals, ff):
    p = ff.p
    m4 = esym(vals, 4, p)
    num = 2 * (esym(vals, 1, p) * (m4 + 1) + 2 * esym(vals, 3, p)) % p
    den = (m4 - 1) % p
    den = den * den % p
    return num * ff.inv[den] % p, den


def board_points(ff, r):
    """All (U,a) with valid square conditions for given r; returns dict of arrays."""
    p = ff.p
    if r in (0, 1) or (2 * r - 1) % p == 0 or (r * r - 1) % p == 0:
        return None
    pp = (r * r - 1) % p
    s = r * ff.inv[(r - 1) % p] % p
    q = (2 * r - 1) * ff.inv[(r - 1) * (r - 1) % p] % p
    M = pp * q % p
    if M in (0, 1):
        return None
    U, A = np.meshgrid(np.arange(1, p, dtype=np.int64), np.arange(1, p, dtype=np.int64), indexing='ij')
    U = U.ravel(); A = A.ravel()
    V = A * A % p * q % p * ff.inv[U] % p
    ok = V != 0
    W1 = ff.sqrt[(1 + U) % p]
    T1 = ff.sqrt[(1 + M * ff.inv[U]) % p]
    W2 = ff.sqrt[(1 + V) % p]
    T2 = ff.sqrt[(1 + M * ff.inv[V]) % p]
    ok &= (W1 > 0) & (T1 > 0) & (W2 > 0) & (T2 > 0)
    U, A, V, W1, T1, W2, T2 = (z[ok] for z in (U, A, V, W1, T1, W2, T2))
    b = V * ff.inv[A] % p
    c = U * ff.inv[A] % p
    d = pp * ff.inv[A] % p
    R0 = r * s % p * W1 % p * T1 % p * W2 % p * T2 % p
    return dict(r=r, s=s, q=q, M=M, pp=pp, U=U, a=A, V=V, b=b, c=c, d=d, R0=R0,
                W1=W1, T1=T1, W2=W2, T2=T2)


def closure(ff, B, sign):
    """returns (e,f,x,G, good) arrays for root sign choice R = sign*R0"""
    p = ff.p
    a, b, c, d, M = B['a'], B['b'], B['c'], B['d'], B['M']
    R = sign * B['R0'] % p
    N = (esym([a, b, c, d], 1, p) * (M + 1) + 2 * esym([a, b, c, d], 3, p)) % p
    den = ff.inv[(M - 1) * (M - 1) % p]
    e = (N - 2 * R) % p * den % p
    f = (N + 2 * R) % p * den % p
    fs, fden = fifth_sum([a, b, c, e], ff)
    x = (fs - d) % p
    G = R5([b, d, e, f, x], p)
    good = fden != 0
    return e, f, x, G, good
