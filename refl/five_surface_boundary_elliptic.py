"""Reduce the rational boundary genus-one plane factor to a double cover and rank its Jacobian."""
import json
from itertools import combinations as choose,product
from math import gcd
from pathlib import Path
from cypari2 import Pari
import sympy as sp

X,Y,Z=sp.symbols('X Y Z');vec=(X,Y,Z)
def order(F,P):
    if F.subs(dict(zip(vec,P)))!=0:return 0
    k=next(i for i,v in enumerate(P) if v);rep={x:(v if i==k else x+v) for i,(x,v) in enumerate(zip(vec,P))}
    f=sp.Poly(F.subs(rep,simultaneous=True),*(x for i,x in enumerate(vec) if i!=k));return min(sum(m) for m in f.monoms())

def points(F):
    mon=sp.lambdify(vec,F,'math');result={}
    for P in product(range(-12,13),repeat=3):
        if not any(P) or gcd(*P)!=1 or next(i for i in P if i)<0 or mon(*P):continue
        result[P]=order(F,P)
    return result

def move(F,M):return sp.Poly(F.xreplace(dict(zip(vec,M*sp.Matrix(vec)))).expand(),*vec).as_expr()

def main():
    records=[json.loads(s) for s in Path('surface-exact-zero-batch1.hl.log').read_text().splitlines() if s.startswith('{')]
    eq=next(r['equation'] for r in records if r['row']=='560,598,599,603,609' and r['stage']=='genus')
    F=sp.Poly(sp.sympify(eq.replace('^','**'),locals={'b':X,'u':Y}),X,Y).homogenize(Z).as_expr();trace=[]
    for _ in range(5):
        pts=points(F);d=sp.total_degree(F);P=max(pts,key=pts.get)
        if d-pts[P]==2:break
        for Qs in sorted(choose(pts,3),key=lambda q:-sum(pts[v] for v in q)):
            M=sp.Matrix.hstack(*map(sp.Matrix,Qs));s=sum(pts[v] for v in Qs)
            if M.det() and s>d:break
        else:raise ValueError((d,pts))
        f=move(F,M);h=sp.Poly(f.xreplace({X:Y*Z,Y:X*Z,Z:X*Y}),*vec)
        ds=[min(m[i] for m in h.monoms()) for i in range(3)]
        F=sp.Poly.from_dict({tuple(m[i]-ds[i] for i in range(3)):v for m,v in h.terms()},vec).primitive()[1].as_expr()
        trace.append(dict(points=Qs,multiplicities=[int(pts[v]) for v in Qs],degree=int(sp.total_degree(F))))
    else:raise RuntimeError('no double pencil')
    m,n=next((m,n) for m,n in choose(sp.eye(3).columnspace(),2) if sp.Matrix.hstack(sp.Matrix(P),m,n).det());M=sp.Matrix.hstack(sp.Matrix(P),m,n)
    A,B,C=sp.Poly(move(F,M).subs(Z,1),X).all_coeffs();D=sp.factor(B**2-4*A*C);c,fs=sp.factor_list(D);D0=sp.expand(c*sp.prod(g for g,k in fs if k%2));co=[int(i) for i in reversed(sp.Poly(D0,Y).all_coeffs())];co+=[0]*(5-len(co));e,d,c,b,a=co
    I=12*a*e-3*b*d+c*c;J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3;par=Pari();E=par.ellminimalmodel(par.ellinit([0,0,0,-27*I,-27*J]));rank=par.ellrank(E)
    pt=next(q for q,v in pts.items() if v==1)
    print(json.dumps(dict(row='560,598,599,603,609',fixed_label=0,steps=trace,smooth_point=pt,centre=P,change=M.tolist(),discriminant=str(D),squarefree=str(D0),minimal=[int(i) for i in E[:5]],rank=[int(i) for i in rank[:2]],torsion=int(par.elltors(E)[0]),points=str(rank[3])),default=str))

if __name__=='__main__':main()
