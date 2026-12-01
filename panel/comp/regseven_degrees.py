# Height-count exponent for RegularSeven: residual square conditions after the conic parametrization.
import sympy as sp
u, v = sp.symbols('u v')
a = 2*u/(1+u**2); al = (1-u**2)/(1+u**2)
b = 2*v/(1+v**2); be = (1-v**2)/(1+v**2)
c = (a+b)/(1+a*b); d = 2*al*be/(1-a**2*b**2)
conds = {'1+ab': 1+a*b, '1-ab': 1-a*b, '1-d^2': 1-d**2, '1-cd': 1-c*d}
tot = 0
for name, e in conds.items():
    n, dd = sp.fraction(sp.factor(sp.together(e)))
    # square-free part of numerator*denominator (a square condition only sees the square class)
    sf = 1
    for f, m in sp.factor_list(sp.expand(n*dd))[1]:
        if m % 2: sf *= f
    du, dv = sp.degree(sf, u), sp.degree(sf, v)
    print(f'{name:6s} square-class part bidegree ({du},{dv})  factors:', [sp.Poly(f, u, v).total_degree() for f, m in sp.factor_list(sp.expand(n*dd))[1] if m % 2])
    tot += du + dv
print('sum of bidegrees of square-class parts:', tot)
# naive count: pairs (u,v) of height <= H  ~ H^4 ; each condition with square-class part of bidegree (p,q)
# has size ~ H^(p+q) (homogenized), probability ~ H^-(p+q)/2
print('height-count exponent alpha = 4 - sum/2 =', 4 - tot/2)
