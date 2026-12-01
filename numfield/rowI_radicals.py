"""Print the Row I septuple at (w,s)=(-3/5,737/400) in radicals (sympy, exact)."""
import sympy as sp
from itertools import combinations
T = sp.Rational(-100, 99); s = sp.Rational(737, 400); p = sp.Rational(-55, 64); q = sp.Rational(-16, 25)
tau = sp.sqrt(T)
d1 = tau**2 * s**2 - 4 * p; d2 = tau**2 * (1 - q)**2 - 4 * q
print('d1 =', d1, ' d2 =', d2, ' 1+T =', 1 + T)
r1, r2 = sp.sqrt(d1), sp.sqrt(d2)
B = sp.radsimp((tau * s + r1) / 2); D = sp.radsimp((tau * s - r1) / 2)
E = sp.radsimp((tau * (1 - q) + r2) / 2); F = sp.radsimp((tau * (1 - q) - r2) / 2)
io = lambda x: sp.radsimp(sp.expand((tau - x) / (1 + tau * x)))
A, C = io(B), io(D)
xs = [tau, A, B, C, D, E, F]
for n, v in zip('tau A B C D E F'.split(), xs):
    print(n, '=', sp.nsimplify(sp.simplify(v)))
for (i, u), (j, v) in combinations(enumerate(xs), 2):
    print(i, j, '1+x_i x_j =', sp.simplify(sp.radsimp(sp.expand(1 + u * v))))
