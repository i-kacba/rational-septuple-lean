"""Sections of S -> P^1_r: points of A_eta(Q(r)) on the closure curve.

E_M: Y^2 = Z(Z+1)(Z+M), M=(r+1)(2r-1)/(r-1); MW(Q(r)) = <P1> + (Z/2)^2, P1=(-(2r-1), 2(2r-1)).
C_M -> E_M, (U,W,T) -> (U, W T U); a point of E_M lifts to C_M iff Z+1 is a square.
For pairs (P,Q) with U=Z(P), V=Z(Q): need UV/q square; then a=sqrt(UV/q), R = r s (Y_P/U)(Y_Q/V).
Test closure G(R)=0 identically in r by evaluating at many rational r (exact Fractions).
"""
import cypari2, itertools, sys
pari = cypari2.Pari(); pari.allocatemem(10**9)
gp = pari
gp("Mr=(r+1)*(2*r-1)/(r-1); a2c=1+Mr; a4c=Mr;")
gp("""ell_add(P,Q)=
 if(P==[0],return(Q)); if(Q==[0],return(P));
 my(l);
 if(P[1]==Q[1], if(P[2]+Q[2]==0, return([0])); l=(3*P[1]^2+2*a2c*P[1]+a4c)/(2*P[2]), l=(Q[2]-P[2])/(Q[1]-P[1]));
 my(x3=l^2-a2c-P[1]-Q[1]); [x3, -(P[2]+l*(x3-P[1]))]""")
gp("ell_neg(P)=if(P==[0],P,[P[1],-P[2]])")
gp("ell_mul(n,P)=my(Q=[0],B=if(n<0,ell_neg(P),P)); for(i=1,abs(n),Q=ell_add(Q,B)); Q")
gp("P1=[-(2*r-1), 2*(2*r-1)]; T0=[0,0]; T1=[-1,0]; T2=[-Mr,0];")
# check P1 on curve
print(gp("simplify(P1[2]^2-P1[1]*(P1[1]+1)*(P1[1]+Mr))"))


def issquare_ratfunc(f):
    return bool(gp.issquare(f))


pts = []
for m in range(-4, 5):
    for T in ('[0]', 'T0', 'T1', 'T2'):
        P = gp(f'ell_add(ell_mul({m},P1),{T})')
        if P == gp('[0]'):
            continue
        Z = P[0]
        if Z == 0 or Z == -1 or gp(f'simplify({Z}+Mr)') == 0:
            continue
        if issquare_ratfunc(gp(f'{Z}+1')):
            pts.append((m, T, P))
print('liftable sections:', [(m, T, str(P[0])[:60]) for m, T, P in pts])

from fractions import Fraction as Fr
sys.path.insert(0, '.')
from model import R5, fifth_sum, esym

RVALS = [Fr(7, 3), Fr(-5, 2), Fr(11, 7), Fr(13, 4)]


def evalpt(expr, rv):
    v = gp(f'subst({expr}, r, {rv})')
    return Fr(str(v)) if '/' in str(v) or str(v).lstrip('-').isdigit() else None


hits = []
for (m1, T1_, P), (m2, T2_, Q) in itertools.product(pts, pts):
    U = P[0]; V = Q[0]
    qq = gp('(2*r-1)/(r-1)^2')
    a2 = gp(f'{U}*{V}/{qq}')
    if not issquare_ratfunc(a2):
        continue
    a = gp(f'issquare({a2},&aa); aa')
    # exact check at several r
    ok_all = True
    for rv in RVALS:
        try:
            rr = rv; pp = rr * rr - 1; s = rr / (rr - 1); q = (2 * rr - 1) / (rr - 1) ** 2; M = pp * q
            Uv = Fr(str(gp(f'subst({U},r,{rv})'))); Vv = Fr(str(gp(f'subst({V},r,{rv})')))
            av = Fr(str(gp(f'subst({a},r,{rv})')))
            YP = Fr(str(gp(f'subst({P[1]},r,{rv})'))); YQ = Fr(str(gp(f'subst({Q[1]},r,{rv})')))
            b = Vv / av; c = Uv / av; d = pp / av
            R = rr * s * (YP / Uv) * (YQ / Vv)
            N = esym([av, b, c, d], 1) * (M + 1) + 2 * esym([av, b, c, d], 3)
            res = []
            for sg in (1, -1):
                e = (N - 2 * sg * R) / (M - 1) ** 2; f = (N + 2 * sg * R) / (M - 1) ** 2
                x = fifth_sum([av, b, c, e]) - d
                res.append(R5(b, d, e, f, x))
            if all(v != 0 for v in res):
                ok_all = False
                break
        except ZeroDivisionError:
            ok_all = False
            break
    if ok_all:
        hits.append((m1, T1_, m2, T2_))
        print('HIT', m1, T1_, m2, T2_, 'U=', U, 'V=', V, flush=True)
print('pairs with a in Q(r) tested; hits:', hits)
