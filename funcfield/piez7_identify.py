"""Identify the 7th element found by fam7 over F_17(t) for the Piezas family: compare with the 70
regular-extension candidates (regular 4th of each triple, regular 5th of each quadruple), reduced mod p,
and print its zero/pole structure mod p."""
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'honest'))
import sympy as sp
from families import FAMILIES
p = int(sys.argv[1]); A = [int(v) for v in sys.argv[2].split(',')]; B = [int(v) for v in sys.argv[3].split(',')]
t = sp.symbols('t')
ents = [sp.cancel(sp.together(e)) for e in FAMILIES['piezas'](t)]
xp = sp.Poly(sum(c * t**k for k, c in enumerate(A)), t, modulus=p), sp.Poly(sum(c * t**k for k, c in enumerate(B)), t, modulus=p)
print('x numerator factors mod p:', sp.factor_list(xp[0].as_expr(), t, modulus=p))
print('x denominator factors mod p:', sp.factor_list(xp[1].as_expr(), t, modulus=p))
def sqrt_ratfunc(f):
    f = sp.factor(sp.together(f)); n, d = sp.fraction(f)
    r = sp.sqrt(sp.factor(n)) / sp.sqrt(sp.factor(d))
    r = sp.powsimp(sp.powdenest(r, force=True), force=True)
    return sp.simplify(r)
def same_mod_p(f):
    n, d = sp.fraction(sp.cancel(sp.together(f)))
    try:
        N = sp.Poly(n, t, domain='QQ'); D = sp.Poly(d, t, domain='QQ')
    except Exception:
        return False
    # compare N*B - D*A mod p (clear denominators)
    L = sp.lcm([sp.fraction(c)[1] for c in N.all_coeffs() + D.all_coeffs()])
    N2 = sp.Poly(N.as_expr() * L, t, modulus=p); D2 = sp.Poly(D.as_expr() * L, t, modulus=p)
    return (N2 * xp[1] - D2 * xp[0]).is_zero
hits = []
for tri in itertools.combinations(range(6), 3):
    a, b, c = [ents[k] for k in tri]
    r = sqrt_ratfunc(a*b + 1); s = sqrt_ratfunc(a*c + 1); u = sqrt_ratfunc(b*c + 1)
    for sg in (1, -1):
        d = a + b + c + 2*a*b*c + sg*2*r*s*u
        if same_mod_p(d): hits.append(('R4', tri, sg))
for quad in itertools.combinations(range(6), 4):
    a, b, c, d = [ents[k] for k in quad]
    root = sqrt_ratfunc((a*b+1)*(a*c+1)*(a*d+1)*(b*c+1)*(b*d+1)*(c*d+1))
    for sg in (1, -1):
        e = ((a+b+c+d)*(a*b*c*d+1) + 2*a*b*c + 2*a*b*d + 2*a*c*d + 2*b*c*d + sg*2*root) / (a*b*c*d - 1)**2
        if same_mod_p(e): hits.append(('R5', quad, sg))
print('matches with regular-extension candidates:', hits)
