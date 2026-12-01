import cypari2, sys, os
pari = cypari2.Pari()
from fractions import Fraction as F
sys.path.insert(0, '..'); import scout_formulas as sf
Q = [F(1,7), F(-7), F(-2457840,628849), F(-12979872,4401943), F(-96360,83167)]
print('quintuple check failures:', sf.check(Q))
a = Q[0]
def img(e, x):
    # 2-descent image on y^2=(x-e1)(x-e2)(x-e3); returns True iff all components squares
    comps = []
    for i in range(3):
        t = x - e[i]
        if t == 0:
            t = (x - e[(i+1)%3]) * (x - e[(i+2)%3])
        comps.append(t)
    return all(sf.is_sq(c) for c in comps)
for (u, v) in [(Q[0], q) for q in []] or [(Q[i], Q[j]) for i in range(2,5) for j in range(i+1,5)]:
    b, c = u, v
    k = a*b*c
    E = pari.ellinit([0, str(a*b+a*c+b*c), 0, str((a+b+c)*k), str(k*k)])
    e = [-b*c, -a*c, -a*b]   # monic roots (x = abc X)
    Ta_x = -b*c               # X = -1/a
    print('triple {1/7,%s,%s}: torsion %s; T_a in 2E: %s; image(T_a)=image(P0) [i.e. -1/a compatible]: %s' % (
        b, c, pari.elltors(E)[1], img(e, Ta_x),
        all(sf.is_sq(t) for t in [(a-c)/a, (a-b)/a])))
