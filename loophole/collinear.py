import ast, sys
from math import gcd
def prim(v):
    g=0
    for c in v: g=gcd(g,abs(c))
    w=tuple(c//g for c in v)
    for c in w:
        if c!=0: return w if c>0 else tuple(-x for x in w)
for fn in sys.argv[1:]:
    tot=0; col=0
    for line in open(fn):
        if not line[0] in '-0123456789': continue
        C=ast.literal_eval(line[line.rindex(' (('):].strip())
        tot+=1
        P=[prim(v) for v in C]
        if len(set(P))<len(P): col+=1; print('COLLINEAR',line.strip())
    print(fn,'designs',tot,'with collinear condition vectors',col)
