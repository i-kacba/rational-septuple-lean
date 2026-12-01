# Generate the generic R5 row lemmas (15) and Piezas lemmas for the C0 file.
from itertools import combinations
V=['a','b','c','d','e']
def prodq(T):
    return ' * '.join(f'q {x} {y}' for x,y in combinations(T,2))
out=[]
k=0
for pr in combinations(V,2):
    T=[x for x in V if x not in pr]
    t1,t2,t3=T; u,v=pr
    w=f'({t1} * {t2} * {t3} * {u} * {v} + 2 * {t1} * {t2} * {t3} + {t1} + {t2} + {t3} - {u} - {v}) / 2'
    out.append(f'''/-- Triple-pair row of `R5`: triple `{t1}{t2}{t3}`, pair `{u}{v}`. -/
theorem r5_tp_{u}{v} {{a b c d e : ℚ}} (h : R5 a b c d e = 0) :
    IsSquare (q {t1} {t2} * q {t1} {t3} * q {t2} {t3} * q {u} {v}) :=
  ⟨{w}, by unfold q; unfold R5 at h; linear_combination (-1 / 4 : ℚ) * h⟩
''')
for om in V:
    B=[x for x in V if x!=om]
    b1,b2,b3,b4=B
    M=f'{b1} * {b2} * {b3} * {b4}'
    N=f'(({b1} + {b2} + {b3} + {b4}) * ({M} + 1) + 2 * ({b1} * {b2} * {b3} + {b1} * {b2} * {b4} + {b1} * {b3} * {b4} + {b2} * {b3} * {b4}))'
    w=f'(({M} - 1) ^ 2 * {om} - {N}) / 2'
    out.append(f'''/-- Board row of `R5`: the six edges of `{''.join(B)}`. -/
theorem r5_bd_{om} {{a b c d e : ℚ}} (h : R5 a b c d e = 0) :
    IsSquare ({prodq(B)}) :=
  ⟨{w}, by unfold q; unfold R5 at h; linear_combination (-({M} - 1) ^ 2 / 4 : ℚ) * h⟩
''')
open('lean/c0_work/lemmas.lean','w').write('\n'.join(out))
print(len(out))
