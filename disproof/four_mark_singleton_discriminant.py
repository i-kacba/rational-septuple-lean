"""Discriminant double cover of the singleton genus-four curve, including its Prym."""
from fractions import Fraction
from flint import fmpz_mpoly_ctx,fmpz_mpoly
from cypari2 import Pari
from four_mark_singleton_rank import DATA
from four_factored_resultant import irreducible_factors
from four_mark_factors import integral,toric_factors

p=Pari();p.default('nbthreads',1);p.allocatemem(128<<20,512<<20,silent=True)
x,y=p('y'),p('x') # y has higher polynomial priority
def parse(s):
    return p(s.replace('**','^').replace('x','varA').replace('y','varB')).substvec(['varA','varB'],[x,y])
F=parse(DATA['reduced']);K=p.Mod(y,F/F.pollead(y))
def coordinate(name,yvalue):
    a,b=[parse(v).subst(y,yvalue) for v in DATA['inverse'][name]]
    return a/b
U,r=[coordinate(n,K) for n in ('U','r')]
m0=U-1;n0=r**2*U/(1+r)**2-1;t=r**2*U-1
A=m0*n0/t; S=m0+n0
E=2*S-A;G=S*S-A*(12+4*t+6/t)-A*E;H=A*S*(6*t+4)/t**2-A*G
P=-2*(A+S)-4*A*t;Q=(A+S)**2-4*(A+A*S+A*t)
v=m0
e1,e2,e3,e4=E+v,G+v*E,H+v*G,v*H
c=(A**2-e4)**2
m=2*(A**2-e4)*A**2*e1-4*A**3*(A*e1+e3)-c*P
n=(A**2*e1)**2-4*A**3*(A**2+A*e2+e4)-c*Q
W=-n/m
assert W**2+P*W+Q==0
disc=E**2*G**2-4*G**3-4*E**3*H-27*H**2+18*E*G*H
rad=t*((2*r+1)**2*t-3*r*(r+2)*(r*r-1))

def square_root(u):
    polynomial=u.charpoly(y).subst(y,y**2)
    fs=[h/h.pollead(y) for h,e in zip(*p.factor(polynomial)) if h.poldegree(y)>0]
    assert len(fs)==2 and all(h.poldegree(y)==3 for h in fs)
    h=fs[0]
    root=-(h.polcoef(2,y)*u+h.polcoef(0,y))/(u+h.polcoef(1,y))
    assert root**2==u

def slopes(values):
    hull=[]
    for i,b in enumerate(values):
        while len(hull)>1:
            a,c=hull[-2];j,d=hull[-1]
            if (d-c)*(i-j)<(b-d)*(j-a):break
            hull.pop()
        hull.append((i,b))
    return [(Fraction(int(b-d),i-j),i-j) for (j,b),(i,d) in zip(hull,hull[1:])]

def branch():
    for value in (U,A,1+W,1+W*m0/A,1+W*n0/A,1+W*E/A+W**2*G/A**2+W**3*H/A**3,disc/rad):square_root(value)
    s=p.varhigher('omitted_entry')
    eq=p.polresultant(F,(s**3-E*s**2+G*s-H).lift(y),y)
    assert [(h.poldegree(s),e) for h,e in zip(*p.factor(eq)) if h.poldegree(s)]==[(9,1)]
    # A nonconstant element of this prime-degree cubic extension generates it.
    assert rad.lift(y).poldegree(y)>0
    C=rad.charpoly(y)
    coeff=[C.polcoef(i,y) for i in range(4)]
    support={str(h/h.pollead(x)) for v in coeff for h in p.factor(v)[0] if h.poldegree(x)>0}
    odd=[]
    for s in sorted(support|{'infinity'}):
        vals=([v.denominator().poldegree(x)-v.numerator().poldegree(x) for v in coeff] if s=='infinity'
              else [int(v.valuation(p(s))) for v in coeff])
        sl=slopes(vals)
        if any(a.numerator%2 for a,b in sl):odd.append((s,sl))
    [(s,sl)]=odd
    assert sl==[(1,1),(0,2)] and p(s).poldegree(x)==18 and p(s).polisirreducible()
    assert p.gcd(p(s),F.poldisc(y)).poldegree(x)==0
    print('Six nongeneric square tests split. The omitted cubic has S3 splitting field.')
    print('A single degree-18 orbit branches in the double cover. Genus 16, Prym dimension 12.')

def simple_prym():
    ring=fmpz_mpoly_ctx.get(('z','k','r'));z,u,r=ring.gens()
    source=fmpz_mpoly(DATA['plane'],ring);t=r*r*u-1
    proj=source.resultant(z-t*((2*r+1)**2*t-3*r*(r+2)*(r*r-1)),'k')
    A=fmpz_mpoly_ctx.get(('k','r')).from_dict({(i,l):a for (i,j,l),a in proj.to_dict().items() if not j})
    g,=[w for w,e in irreducible_factors(A) if w.degrees()[0]>0]
    assert g.degrees()[0]==7
    a,b=p('k'),p('r');gg=p(str(g));full=gg.subst(a,a*a)
    for prime,ds in [(59,[1,5,6]),(79,[4,8])]:
        assert integral(p,gg,a,b,prime) or integral(p,gg,b,a,prime)
        assert integral(p,full,a,b,prime) or integral(p,full,b,a,prime)
        assert sorted(toric_factors(p,gg,a,b,prime))==[2,2]
        assert sorted(toric_factors(p,full,a,b,prime))==sorted(ds+[2,2])
        assert sorted(toric_factors(p,gg,a,b,prime,square_cover_prym=True))==ds
    print('Prym ordinary factor degrees (1,5,6) at 59 and (4,8) at 79.')

def point_lifts():
    # At (0,-1), y is a power series in x with derivative F_y a unit.
    # At (1,0) use y as parameter since F_x is nonzero.
    for a,b,swap,want in [(0,-1,False,(2,'36')),(1,0,True,(0,'9/64'))]:
        local=p.varlower('singleton_local');T=p.Ser(local,local,40)
        xx=p(a)+T if not swap else p(a)+0*T
        yy=p(b)+T if swap else p(b)+0*T
        def ev(h):return h.substvec([x,y],[xx,yy])
        assert ev(F.deriv(x if swap else y)).polcoef(0,local)
        for _ in range(7):
            step=ev(F)/ev(F.deriv(x if swap else y))
            if swap:xx-=step
            else:yy-=step
        assert ev(F)==0
        def val(key):
            h,g=[ev(parse(s)) for s in DATA['inverse'][key]]
            return h/g
        U,R=val('U'),val('r');t=R**2*U-1
        z=t*((2*R+1)**2*t-3*R*(R+2)*(R**2-1))
        m=int(z.valuation(local));assert (m,str(z.polcoef(m,local)))==want
    # Values of the ratio of the two tritangents over F5, at the same two points.
    def ratio(a,b):return (1+3*a+4*b+2*a*b)*pow(a+b+2*a*b,-1,5)%5
    assert ratio(0,-1)==3 and ratio(1,0)==4 and pow(3*pow(4,-1,5)%5,2,5)==4
    print('Both base points lift. Their difference pairs nonsquare with a 2-torsion character at 5.')

if __name__=='__main__':branch();simple_prym();point_lifts()

