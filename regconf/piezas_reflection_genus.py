"""Normalize the row-I invariant projection, and inspect the row-II discriminant."""
from argparse import ArgumentParser
from math import sqrt

import sympy as z
from piezas_reflection_elim import first_quotient, second_quotient, p,q,s,w


def genus_I():
    F, _, _ = first_quotient()
    assert F.subs({w:2,s:-2})==0 and z.diff(F,s).subs({w:2,s:-2})!=0
    h,v=z.symbols('h v')
    disc=z.factor_list(z.discriminant(F,s),w)[1]
    assert sorted((z.degree(f,w),n) for f,n in disc)==[(1,2),(1,19),(1,34),(9,1)]
    R=next(f for f,n in disc if z.degree(f,w)==9)
    assert z.gcd(R,z.Poly(F,s).LC())==1 and z.gcd(R,z.diff(R,w))==1
    def initial(f,place):
        _,c=min(z.Poly(z.expand(f),place).terms())
        return z.factor(c)
    p0=z.cancel(F.subs(s,2+w*w*v)/w**8)
    assert z.expand(initial(p0,w)+(v+1)**3*(v+2))==0
    assert z.expand(initial(p0.subs(v,-1+w*w*v),w)+4*(v-4))==0
    assert z.expand(initial(p0.subs(v,-1-2*w-4*w*w+w**3*v),w)-2*(v*v+16*v+62))==0
    assert z.expand(initial(F.subs({w:-1+h,s:z.Rational(3,2)+h*v}),h)-(32*v*v-56*v+23))==0
    assert z.factor(z.cancel(F.subs({w:1+h*h,s:v/h**3})).subs(h,0))==(v*v-2)**2
    vals=[(i,z.degree(c,w),z.Poly(c,w).LC()) for (i,),c in z.Poly(F,s).terms()]
    assert vals==[(4,7,2),(3,8,-11),(2,11,2),(1,12,-1),(0,11,-4)]
    print('Row I invariant geometric genus 3. Ramification 3 at w=1 and 9 at simple discriminant roots.')
    print('Normalized point counts:')
    table=z.Poly(F,w,s).terms()
    for prime in (43,59,67,79,101,127,151,181,211,251):
        red=z.Poly(R,w,modulus=prime)
        if red.degree()!=9 or z.gcd(red,red.diff()).degree()!=0 or any(R.subs(w,j)%prime==0 for j in (0,1,-1)):
            continue
        sq={i*i%prime for i in range(1,prime)}
        count=0
        for w0 in range(2,prime-1):
            coeff=[sum(int(c)*pow(w0,i,prime) for (i,jj),c in table if jj==j)%prime for j in range(5)]
            count+=sum(sum(c*pow(s0,j,prime) for j,c in enumerate(coeff))%prime==0 for s0 in range(prime))
            if (2*w0)%prime==1:
                count+=1
        count+=2+2*(2 in sq)               # w=0
        count+=1                          # w=1
        count+=2*(3 in sq)+2*(10 in sq)    # w=-1
        count+=2+2*(prime-1 in sq)         # infinity
        assert abs(count-(prime+1))<=6*sqrt(prime)
        print(prime,count)


def information_II():
    from cypari2 import Pari

    H,_,_,_=second_quotient()
    for j in range(-6,16):
        ff=z.Poly(H.subs(q,j),p)
        if ff.is_zero:
            continue
        fac=z.factor_list(ff)[1]
        print('II q=',j,[(v.degree(),m) for v,m in fac],flush=True)
        for poly, m in fac:
            if poly.degree()==1 and m==1:
                print('II simple rational point',j,-poly.nth(0)/poly.nth(1),flush=True)
    pari=Pari()
    Q=pari('xq'); P=pari.varhigher('xp')
    pol=pari.Pol([sum(int(c)*Q**j for (j,),c in z.Poly(v,q).terms()) for v in z.Poly(H,p).all_coeffs()],P)
    disc=pari.poldisc(pol,P)
    fs=pari.factor(disc)
    print('II discriminant factors',[(str(f) if int(f.poldegree())<=4 else int(f.poldegree()),int(m))
          for f,m in zip(fs[0],fs[1])],flush=True)


if __name__=='__main__':
    arg=ArgumentParser(description=__doc__)
    arg.add_argument('--II', action='store_true')
    opts=arg.parse_args()
    if opts.II:
        information_II()
    else:
        genus_I()
