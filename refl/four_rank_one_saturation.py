"""Bound the height of any missing generator using the homogeneous duplication map."""
import json
from fractions import Fraction
from math import gcd,isqrt,lcm
from sympy import Poly,QQ,gcdex,integer_nthroot,symbols
from four_height import root
from four_low_lifts import P
from four_rank_one_lifts import ROWS
from four_low_queue import ROOT

def audit(coeff,gen,tor):
    _,a,_,b,c=coeff
    x=symbols('x')
    forms=[Poly(e,x,domain=QQ) for e in
           (x**4-2*b*x*x-8*c*x+b*b-4*a*c,4*(x**3+a*x*x+b*x+c))]
    arch=[]
    den=[]
    for reciprocal in (False,True):
        f,g=[Poly.from_list([v.nth(i) for i in range(5)],x,domain=QQ) for v in forms] if reciprocal else forms
        u,v,w=gcdex(f,g)
        assert w==u*f+v*g==1
        cs=[Fraction(q) for q in u.all_coeffs()+v.all_coeffs()]
        arch.append(sum(map(abs,cs)))
        den.append(lcm(*(q.denominator for q in cs)))
    C=max(arch)*lcm(*den)
    M=max(sum(map(abs,f.all_coeffs())) for f in forms)
    # h_x differs from the canonical x-height by at most log(C)/3 below,
    # and log(M)/3 above. A divisor of the proposed generator modulo
    # torsion of index >=2 has at most one quarter of its canonical height.
    bound,_=integer_nthroot(int(C**4*max(1,abs(gen[0]))**3*M),12)
    E=P.ellinit(coeff)
    known={}
    for n in range(-16,17):
        for j,t in enumerate(([0],tor) if tor else ([0],)):
            point=E.elladd(E.ellmul(gen,n),t)
            if len(point)==2:
                xx,yy=(Fraction(str(v)) for v in point)
                known[xx,yy]=[n,j]
    finite=[]
    for v in range(1,isqrt(bound)+1):
        for i in range(-bound,bound+1):
            if gcd(i,v)!=1:continue
            xx=Fraction(i,v*v)
            yy=root(xx**3+a*xx**2+b*xx+c)
            if yy is not None:
                for y0 in {yy,-yy}:
                    coords=(xx,y0)
                    assert coords in known,coords
                    finite.append([str(xx),str(y0),*known[coords]])
    return dict(model=coeff,arch_lower_inverse=list(map(str,arch)),bezout_denominators=den,
                C=str(C),M=int(M),possible_generator_x_height_bound=bound,finite_points=finite)
if __name__=='__main__':
    out={}
    for row,i,c,g,t in ROWS:
        out[row]=audit(c,g,t)
        print(row,out[row]['possible_generator_x_height_bound'],len(out[row]['finite_points']))
    (ROOT/'rank_one_saturation.json').write_text(json.dumps(out,indent=2))
