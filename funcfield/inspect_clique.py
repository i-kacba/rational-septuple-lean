"""Inspect a clique printed by ffs2/fftw: for each entry its zeros/poles on P^1(F_p) (or 'irr'),
and for each pair the factorisation of the numerator form of x_i x_j + 1 and of F=(..)*B_i*B_j.
usage: python3 -I inspect_clique.py p 'CLIQUE line'"""
import sys
import sympy as sp
p = int(sys.argv[1]); line = sys.argv[2]
t = sp.symbols('t')
body = line.split(':', 1)[1].replace('x1=', '').split()
def parse(s):
    a, b = s.split(')/(')
    A = [int(v) for v in a.strip('(').split(',')]
    B = [int(v) for v in b.strip(')').split(',')]
    return A, B
fs = [parse(s) for s in body]
def poly(c): return sp.Poly(sum(ci * t**i for i, ci in enumerate(c)), t, modulus=p)
def roots_form(c):
    """roots on P^1 of the form with coeffs c (degree len(c)-1), with multiplicities"""
    e = len(c) - 1; P = poly(c); out = []
    if P.is_zero: return ['ZERO']
    d = P.degree();
    if e - d > 0: out.append(('inf', e - d))
    for g, m in sp.factor_list(P.as_expr(), t, modulus=p)[1]:
        g = sp.Poly(g, t, modulus=p)
        if g.degree() == 1:
            r = (-int(g.all_coeffs()[1]) * pow(int(g.all_coeffs()[0]), -1, p)) % p
            out.append((r, m))
        else:
            out.append(('deg%d:%s' % (g.degree(), g.as_expr()), m))
    return out
for k, (A, B) in enumerate(fs):
    print('x%d' % k, 'A=', A, 'B=', B, ' zeros', roots_form(A), ' poles', roots_form(B))
def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i + j] = (c[i + j] + x * y) % p
    return c
for i in range(len(fs)):
    for j in range(i + 1, len(fs)):
        (A1, B1), (A2, B2) = fs[i], fs[j]
        n1 = mul(A1, A2); n2 = mul(B1, B2)
        N = [(x + y) % p for x, y in zip(n1, n2)]
        print('pair', i, j, 'numerator roots', roots_form(N), ' denominator roots', roots_form(n2))
