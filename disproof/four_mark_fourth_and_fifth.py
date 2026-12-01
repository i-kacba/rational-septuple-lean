"""Use the four known quintuple omissions before projecting the two marks through the spare."""
from fractions import Fraction
import sympy as sp
from cypari2 import Pari
from flint import fmpz_mpoly as poly, fmpz_mpoly_ctx as ctx
from four_mark_priority import ROOT,REFL,read


def spare_equations(a_index, extra):
    _,U,r = sp.field('U,r',sp.QQ)
    bonds = {(4,5):r*r*U,(4,6):U,(5,6):r*r*U/(1+r)**2}
    def product(i,j):
        return bonds[tuple(sorted((i,j)))]-1
    b,c = sorted({4,5,6}-{a_index})
    x,z,t = product(a_index,b),product(a_index,c),product(b,c)
    A,S = x*z/t,x+z
    first = 2*S-A
    second = S**2-A*(12+4*t+6/t)-A*first
    third = A*S*(6*t+4)/t**2-A*second
    p = -2*(A+S)-4*A*t
    q = (A+S)**2-4*(A+A*S+A*t)
    if extra=='fourth':
        m = -2*first-4*third/A-p
        n = first**2-4*(A+second)-q
    else:
        v = {a_index:A,b:x,c:z}[extra]
        e1,e2,e3,e4 = first+v,second+v*first,third+v*second,v*third
        lead = (A**2-e4)**2
        m = 2*(A**2-e4)*A**2*e1-4*A**3*(A*e1+e3)-lead*p
        n = (A**2*e1)**2-4*A**3*(A**2+A*e2+e4)-lead*q
    return p,q,m,n,z


def numerator(value):
    ring = ctx.get(('U','r'))
    coefficients = value.numer.to_dict()
    assert all(c.denominator==1 for c in coefficients.values())
    return ring.from_dict({ij:int(q) for ij,q in coefficients.items()})


def signed_equation(a_index, extra):
    p,q,m,n,_=spare_equations(a_index,extra)
    cut = n**2-p*n*m+q*m**2
    ring = ctx.get(('U','r'))
    F = numerator(cut)
    forms = F.factor()[1]
    guard = poly('U*r*(r-1)*(r+1)*(2*r+1)*(r+2)*(U-1)*(U*r^2-1)*(U*r^2-(r+1)^2)',ring)
    return [h for h,_ in forms if guard%h]


COMMON_ROW = '315,560,579,610'
SURVIVING = '26251a0e4c48cdac'
# (resultant degree, all rational u) for each formerly open unsigned plane.
COMMON_ROOTS = {
    '43558d57c34448aa': (568, ['0','1/4','1']),
    'b909b11755a0b0ee': (522, ['-1/32','0','1/9','1/4','1']),
    '8c05f282ed4c499e': (2495, ['0','1/9','1/4','1']),
    '9366e6f2ed5772d1': (1538, ['0','1/9','1/4','1']),
    'eee72c44fbc255cc': (2636, ['0','1/4','1']),
}


def common_fourth(only=None, replay_resultants=True):
    from four_pool_genus import forms
    from four_height import tag
    from math import isqrt
    row=COMMON_ROW
    eq, = signed_equation(6,'fourth')
    full=ctx.get(('r','v','u'));r,v,u=full.gens()
    h=full.from_dict({(j,i,0):c for (i,j),c in eq.to_dict().items()}).resultant(r*r*v-u,'r')
    ring=ctx.get(('v','u'))
    H=ring.from_dict({(i,j):c for (_,i,j),c in h.to_dict().items()})
    v,u=ring.gens()
    while not H%v:H//=v
    model=read(ROOT/'regconf/four_mark_batch'/row/'model.json')
    tags=[tag(str(f)) for f in forms(model)]
    par=Pari();par.default('nbthreads',1);par.allocatemem(128<<20,512<<20,silent=True)
    pu=par('u')
    PH=par(str(H));certs={}
    def square(z):
        return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
    for ident,s in zip(tags,model['factors']):
        if ident not in {*COMMON_ROOTS,SURVIVING} or only and ident not in (only,SURVIVING):continue
        f=poly(s,ring)
        if not H%f:
            assert ident==SURVIVING and (H//f).is_constant()
            print('necessary factor',ident,flush=True)
            continue
        expected_degree, expected_roots = COMMON_ROOTS[ident]
        if replay_resultants:
            res=f.resultant(H,'v')
            assert res and res.degrees()[1]==expected_degree
            pol=par.Polrev([int(res[0,i]) for i in range(expected_degree+1)])
            assert {str(x) for x in par.nfroots(None,pol)}==set(expected_roots)
        pairs=set();F=par(str(f))
        for value in expected_roots:
            root=par(value);x=Fraction(value)
            if x in (0,1) or not square(x):continue
            gcd=par.gcd(F.subst(pu,root),PH.subst(pu,root));assert gcd
            for other in par.nfroots(None,gcd):
                y=Fraction(str(other))
                if y==x or y in (0,1) or not square(y):continue
                pairs.add((x,y))
        print(ident,'degree',expected_degree,'candidate u',expected_roots,'square pairs',sorted(pairs),flush=True)
        assert not pairs
        certs[ident]=sorted(pairs)
    return certs


CONIC_ROW = '315,579,595,610'
CONIC_TAG = '641f287d17836979'


def conic():
    from four_height import tag
    from four_mark_relabel import GUARDS
    par=Pari();par.default('nbthreads',1)
    _,_,m,n,z=spare_equations(6,4)
    f, = [h for h in signed_equation(6,4) if tag(str(h))==CONIC_TAG]
    assert str(f)==read(REFL/'four_low_batch'/CONIC_ROW/'dkms_model.json')['forms'][CONIC_TAG]
    assert not numerator(n+m*z)%f
    res=f.resultant(numerator(m),'U')
    assert res and {Fraction(str(q)) for q in par.nfroots(None,par(str(res)))}==GUARDS
    from four_mark_factors import integral, toric_factors
    survivor='63072dafea51406c'
    source=REFL/'four_low_batch'/CONIC_ROW
    genus=read(source/(survivor+'.dkms.json'))['genus']
    F=par(read(source/'dkms_model.json')['forms'][survivor].replace('U','k'))
    k,r=par('k'),par('r')
    assert genus['exact'] and genus['low']==4 and genus['abs_certificate']
    assert integral(par,F,k,r,17) and toric_factors(par,F,k,r,17)==[4]
    print('Conic forces scaled spare = scaled entry 5. All exceptional parameters are signed guards.')


def check_blocks():
    from exceptional_four_real import equations
    from four_mark_relabel import signature
    assert signature(COMMON_ROW,(0,1,2,3,5,6,4))==signature('315,316,560,579',range(7))
    common = set(range(1,7))
    base = {tuple(sorted(common-{i})) for i in (1,2,3,6)}
    for key,extra in [(COMMON_ROW,(0,1,2,3)),(CONIC_ROW,(0,1,2,3,4))]:
        assert set(equations(tuple(map(int,key.split(',')))))=={('R',v) for v in base|{extra,(0,4,5,6)}}


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--fibres-only',action='store_true',help='Use recorded rational roots and replay all specialised gcds.')
    parser.add_argument('--only',choices=sorted(COMMON_ROOTS))
    args=parser.parse_args()
    check_blocks()
    conic()
    common_fourth(args.only,not args.fibres_only)
