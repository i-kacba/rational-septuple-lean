from selmer import *
import sympy as s
x=s.symbols('x');Q=s.QQ
mon=lambda g:s.Poly(g,x,domain=Q).monic().as_expr()
def parts(facs):
    if not facs:yield [];return
    f,*rest=facs
    if s.degree(f,x)==2:
        for rem in parts(rest):yield [[f]]+rem
    else:
        for j,v in enumerate(rest):
            if s.degree(v,x)>1:continue
            for rem in parts(rest[:j]+rest[j+1:]):yield [[f,v]]+rem

def key(groups):return frozenset(frozenset(x) for x in groups)

def visit(facs,L,back=None,path=(),limit=4,output=None):
    for idx,groups in enumerate(parts(facs)):
        if key(groups)==back:continue
        g=[s.Poly(prod(gr),x,domain=Q) for gr in groups];D=s.det(s.Matrix([[t.nth(i) for i in range(3)] for t in g]));
        if not D:continue
        new=[];scalar=L/D
        for i in range(3):
            A,B=g[(i+1)%3],g[(i+2)%3];h=A.diff()*B-B.diff()*A;co,fs=h.factor_list();scalar*=h.LC()
            ls=[v.monic().as_expr() for v,e in fs];
            if h.degree()==1:ls+=[s.Integer(1)]
            new.append(ls)
        splits=sum(len(gr)==2 for gr in new);now=path+(idx,)
        if splits>=2 and output is None:print(now,'rational branch count',2*splits,flush=True)
        if splits==3 and output is not None:output(now,[f for gr in new for f in gr],scalar)
        if len(now)<limit and splits>=2:visit([f for gr in new for f in gr],scalar,key(new),now,limit,output)

if __name__=='__main__':visit([x-s.Integer(r) for r in model(xs[-1])]+[s.Integer(1)],s.Integer(1))
