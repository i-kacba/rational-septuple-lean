"""Check the Prym determinant, the two PARI descents, and all residue classes at 3.
Run from the work directory with venv/bin/python disproof/prym598.py.
"""
from itertools import product
import sympy as sp
from cypari2 import Pari
from curve_quotients import X, Y, Z, p, s, smooth, swap_model, quartic

q1 = (X+Y)**2 + 4*Y*Z + 4*Z**2
q2 = X*Z - 2*Y**2 - 3*Y*Z - 2*Z**2
q3 = 4*(X+Y)**2 + 4*X*Z + 12*Y*Z + 9*Z**2
quadrics = (q1,q2,q3)
boundary = [(0,1,0,1,-2), (2,-1,0,1,-2), (0,-1,1,-1,1), (1,-1,1,0,1)]

def certify_maps():
    _,q = swap_model()
    forms,h,_ = quartic(q)
    assert sp.expand(q1*q3-q2**2-4*h) == 0
    assert smooth(h,3)
    anti_u = 4*p**2*s-12*p**2+3*p*s**3+11*p*s**2-8*p*s+4*p-s**5-2*s**4+2*s**3-s**2
    anti_v = 3*p**2*s+16*p**2+7*p*s**3-p*s**2-20*p*s-2*s**5-s**4+5*s**3+s**2+s
    for f,Q in zip((anti_u**2,anti_u*anti_v,anti_v**2),quadrics):
        eq = f-(s**2-4*p)*Q.subs(dict(zip((X,Y,Z),forms)))
        assert sp.rem(eq.expand(),q,p)==0
    t=sp.symbols('t')
    gram=sp.hessian(q1+2*t*q2+t**2*q3,(X,Y,Z))/2
    sextic=16*t**6+16*t**4+8*t**2+1
    assert sp.expand(-gram.det()-4*sextic)==0
    assert sp.gcd(sextic,sp.diff(sextic,t))==1
    print('Prym determinant and cover identities verified.')

def ranks():
    par=Pari()
    par.default('nbthreads',1)
    for coeff,n in (([0,16,0,128,256],3),([0,8,0,16,16],5)):
        E=par.ellinit(coeff)
        rank=E.ellrank();tors=E.elltors()
        assert list(rank[:2])==[0,0] and int(tors[0])==n
        print('PARI',coeff,'rank bounds',rank,'torsion',tors,'#E(F3)',E.ellcard(3))

def residue_classes():
    quad_vals=sp.lambdify((X,Y,Z),quadrics)
    rational=[(x,y,z,e*u,e*v) for x,y,z,u,v in boundary for e in (-1,1)]
    for x,y,z,u,v in rational:
        assert quad_vals(x,y,z)==(u*u,u*v,v*v)
    def norm(V):
        a=next(v%3 for v in V if v%3)
        return tuple(v*pow(a,-1,3)%3 for v in V)
    reductions={norm(V) for V in rational}
    actual=set()
    for x,y,z,u,v in product(range(3),repeat=5):
        if not any((x,y,z)) or any((a-b)%3 for a,b in zip(quad_vals(x,y,z),(u*u,u*v,v*v))):
            continue
        actual.add(norm((x,y,z,u,v)))
    assert len(actual)==8 and actual==reductions
    print('Every one of the eight projective F3 points has a distinct listed rational lift.')

if __name__=='__main__':
    certify_maps()
    ranks()
    residue_classes()
