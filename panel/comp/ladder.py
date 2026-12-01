# alpha6 from the union (Rathbun 2001 + rStation paper 9 table), and first-septuple height under the ladder model.
import re, sys, math
from fractions import Fraction as F
ROOT = sys.argv[1]
def canon(s):
    a = tuple(sorted(s)); b = tuple(sorted(-x for x in s)); return min(a, b)
U = set()
for line in open(f'{ROOT}/lit/rathbun_2001_sextuples.txt'):
    m = re.match(r'\((\d+)\)\s*\[([^\]]*)\]', line.strip())
    if m: U.add(canon([F(t.strip()) for t in m.group(2).split(',')]))
txt = open(f'{ROOT}/lit/rs/p9.txt').read()
for m in re.finditer(r'\|\s*(\d+)\s*\|\s*\\\{(.*?)\\\}\s*\|', txt):
    els = []
    for t in re.finditer(r'(-?)\\tfrac\{(\d+)\}\{(\d+)\}|(-?)(\d+)(?=\s*(?:,|$))', m.group(2)):
        els.append(F(int(t.group(2)), int(t.group(3))) * (-1 if t.group(1) else 1) if t.group(2) else F(int(t.group(5))) * (-1 if t.group(4) else 1))
    if len(els) == 6: U.add(canon(els))
H = sorted(max(max(abs(x.numerator), x.denominator) for x in s) for s in U)
pts = [(T, sum(1 for h in H if h < T)) for T in (2000, 3000, 5000, 7000, 10000, 20000, 50000, 1e5)]
print('union size', len(U)); print('N6(<T) up to sign:', pts)
for (T1, n1), (T2, n2) in zip(pts, pts[1:]): print(f'  local alpha6 {T1}-{T2}: {math.log(n2/n1)/math.log(T2/T1):.2f}')
lx = [math.log(T) for T, n in pts[:5]]; ly = [math.log(n) for T, n in pts[:5]]
mx, my = sum(lx)/5, sum(ly)/5
a6 = sum((x-mx)*(y-my) for x, y in zip(lx, ly))/sum((x-mx)**2 for x in lx)
print(f'  LSQ alpha6 over 2000..1e4 = {a6:.2f}')
# ladder: N7(2000) up to sign from the extrapolated log-drop (stats.py): 1.1e-3 .. 1.6e-3
for n7 in (1.1e-3, 1.6e-3):
    for a7 in (0.8, 0.6, 0.4, 0.2):
        Tstar = 2000 * (1/n7)**(1/a7)
        print(f'  N7(2000)={n7:.1e} alpha7={a7}: first septuple expected near height {Tstar:.1e}; N7(1e4)={n7*5**a7:.1e}, N7(1e6)={n7*500**a7:.1e}')
