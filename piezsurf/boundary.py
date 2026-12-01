"""Boundary curve Z0 = S cap {x=0}.

On Z0: {a,b,c,e} regular (e = regular fourth of abc), d = other fifth of abce, f = other fifth of abcd,
plus Piezas(abcd; ad|bc) and {b,d,e,f} regular.  Triple space parametrized rationally by (a,k,mu):
  b=(k^2-1)/a, alpha=2(a mu-b)/(b-a mu^2), u=1+alpha (=sqrt(ac+1)), v=1+mu*alpha (=sqrt(bc+1)),
  c=alpha(alpha+2)/a.
Piezas branch: abcd = (2v-1)(v+1)/(v-1)  (or v -> -v).
"""
import sys, time
from fractions import Fraction as Fr
from pari_closure import gp

gp('''bnd(a,k,mu,sg,sv)=
 my(b=(k^2-1)/a, al=2*(a*mu-b)/(b-a*mu^2), u=1+al, v=1+mu*al, c=al*(al+2)/a, e, d, f, E1, E2);
 e=a+b+c+2*a*b*c+sg*2*k*u*v;
 d=fsum([a,b,c,e]);
 f=fsum([a,b,c,d])-e;
 E1=a*b*c*d*(sv*v-1)-(2*sv*v-1)*(sv*v+1);
 E2=(b+d+e+f)^2-4*(1+b*d+b*e+b*f+d*e+d*f+e*f+b*d*e*f);
 [E1,E2,[a,b,c,d,e,f]]''')

if __name__ == '__main__':
    # locate P0 parameters and sign choices
    a0 = Fr(363, 680); b0 = Fr(136, 165); c0 = Fr(600, 187)
    for k in (Fr(6, 5), Fr(-6, 5)):
        for u in (Fr(28, 17), Fr(-28, 17)):
            for v in (Fr(21, 11), Fr(-21, 11)):
                al = u - 1
                if al == 0:
                    continue
                mu = (v - 1) / al
                for sg in (1, -1):
                    for sv in (1, -1):
                        L = gp(f'bnd({a0},{k},{mu},{sg},{sv})')
                        vals = [str(x) for x in L[2]]
                        if L[0] == 0 and L[1] == 0:
                            print('P0 params k', k, 'u', u, 'v', v, 'mu', mu, 'sg', sg, 'sv', sv, vals)
