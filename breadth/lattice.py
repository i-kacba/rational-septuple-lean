"""Conservative rational Néron–Tate bounds and exact ellipsoid enumeration."""
from math import isqrt
from gmpy2 import mpq


def log_upper(n):
    return mpq(n.bit_length()*694, 1000)


def log_lower(n):
    return mpq((n.bit_length()-1)*693, 1000)


def sqrt_upper(q):
    scale = 2**16
    return mpq(isqrt(int(q*scale**2))+1, scale)


def duplication_limits(E):
    b2, b4, b6, b8 = (int(E[i]) for i in range(5, 9))
    C = max(1+abs(b4)+2*abs(b6)+abs(b8), 4+abs(b2)+2*abs(b4)+abs(b6))
    # The Sylvester matrix columns have l1 norm <= C. Hadamard gives
    # <= C^7 per adjugate entry, hence <= 8*C^7 per Bezout identity.
    # Retain the pilot's looser coefficient bound for reproducibility.
    return log_upper(C), log_upper(5040*C**7)


def height_interval(pari, E, P, limits, n):
    X = pari.ellmul(E, P, 2**n)
    H = 1 if len(X) == 1 else max(abs(int(X[0].numerator())), int(X[0].denominator()))
    upper, lower = limits
    power = 4**n
    return ((log_lower(H)-lower/3)/power, (log_upper(H)+upper/3)/power)


def square_part(M):
    """LDL^T factorization over Q with no pivoting."""
    n = len(M)
    L = [[mpq(0)]*n for _ in range(n)]
    D = [mpq(0)]*n
    for i in range(n):
        L[i][i] = mpq(1)
        D[i] = M[i][i]-sum(L[i][k]**2*D[k] for k in range(i))
        if D[i] <= 0:
            return None
        for j in range(i+1, n):
            L[j][i] = (M[j][i]-sum(L[i][k]*L[j][k]*D[k] for k in range(i)))/D[i]
    return L, D


def certified_ellipsoid(pari, E, gens, P0, target):
    limits = duplication_limits(E)
    r = len(gens)
    for k in range(3, 8):
        def height(P):
            return height_interval(pari, E, P, limits, k)

        diag = [height(P) for P in gens]
        M = [[mpq(0)]*r for _ in range(r)]
        for i in range(r):
            M[i][i] = diag[i][0]
        for i in range(r):
            for j in range(i):
                lo, hi = height(pari.elladd(E, gens[i], gens[j]))
                lo = (lo-diag[i][1]-diag[j][1])/2
                hi = (hi-diag[i][0]-diag[j][0])/2
                M[i][j] = M[j][i] = (hi+lo)/2
                # 2|c_i c_j| <= c_i^2 + c_j^2.
                M[i][i] -= (hi-lo)/2
                M[j][j] -= (hi-lo)/2

        factors = square_part(M)
        if factors is not None:
            break
    else:
        raise ArithmeticError('failed to certify positive-definite height lower bound')

    L, D = factors
    radius = ((sqrt_upper(target)+sqrt_upper(max(mpq(0), height(P0)[1])))/2)**2
    v = [0]*r

    def walk(i, h):
        if i < 0:
            yield tuple(v)
            return
        c = sum((v[j]*L[j][i] for j in range(i+1, r)), mpq(0))
        a, b = int(c.numerator), int(c.denominator)
        length = isqrt(int(h*b*b/D[i]))
        for z in range(-((a+length)//b), (length-a)//b+1):
            v[i] = z
            yield from walk(i-1, h-D[i]*(z+c)**2)

    return list(walk(r-1, radius))
