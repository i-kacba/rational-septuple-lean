"""Fixed-product Piezas/common-completion curves from rational weak controls."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path

import sympy as S
from cypari2 import Pari


VARIANTS=('I','II','H25')
VALUES=[tuple(map(Q,line.split())) for line in (
    '363/680 136/165 600/187 1054/165 -319/2040 8325/1496 0',
    '78/35 4288/1365 -3675/17576 377/840 -56/195 2475/728 0',
    '13/84 -28224/8125 13/84 -1475/273 -42944/6825 -2331/1300 -2331/1300',
)]
CLOSURES=[(('5',(0,1,2,4,6)),('5',(1,3,4,5,6))),
          (('4',(0,1,4,6)),('5',(1,3,4,5,6))),
          (('4',(0,1,4,6)),('4',(2,3,5,6)))]
u,z,e=S.symbols('u z e')


def esym(vals,k):
    return sum(prod(group) for group in combinations(vals,k))


def r5quad(v,zscale):
    m=1-zscale*zscale*prod(v)
    ss=sum(v)
    return (zscale*m*m, 2*zscale*ss*m-4*(zscale*ss+zscale*zscale*esym(v,3)),
            zscale*ss*ss-4*(1+zscale*esym(v,2)+zscale*zscale*prod(v)))


def r4quad(v,zscale):
    ss=sum(v)
    return zscale,-2*zscale*(ss+2*zscale*prod(v)),zscale*ss*ss-4*(1+zscale*esym(v,2))


def completion_quadratics(relations, vals, scale):
    for kind, block in relations:
        quadratic = r4quad if kind == '4' else r5quad
        yield quadratic(tuple(vals[j] for j in block[:-1]),scale)


def controls(i):
    a,b,c,d,*_=VALUES[i]
    return a*d,b*c,a*b,a*a


def closure_data(p0,q0,relations):
    p0,q0=map(S.Rational,(p0,q0))
    core=(1,u/z,q0/u,p0/z)
    field=S.QQ.frac_field(u,z)
    QA,QB,QC=map(S.cancel,r5quad(core,z))
    board=S.Poly(QA*e*e+QB*e+QC,e,domain=field).monic()

    def poly(v):
        return S.Poly(v,e,domain=field).rem(board)

    f=-QB/QA-e
    first, second=completion_quadratics(relations,(*core,e,f),z)
    A,B,C=map(poly,first)
    X,Y,Z=map(poly,second)
    L=(A*Y-B*X).rem(board); N=(A*Z-C*X).rem(board)
    R=(N*N-L*(B*Z-C*Y)).rem(board)
    return board, R, L, N


def equation_data(i):
    return closure_data(*controls(i)[:2],CLOSURES[i])


def norm_factors(board,R):
    c=R.nth(0); d=R.nth(1)
    norm=S.cancel(c*c-c*d*board.nth(1)+d*d*board.nth(0))
    ff=S.factor_list(norm.as_numer_denom()[0],u,z)[1]
    return ff


def norm_poly(i):
    return norm_factors(*equation_data(i)[:2])


def jac_slice(i):
    from superpositions_weak import jacobian
    from six_block_modular import rank_mod

    vals=VALUES[i]
    mark=('P',6,(4,5),((0,3),(1,2)))
    rows=jacobian(vals,(mark,*CLOSURES[i]))
    rows.append([vals[3],0,0,vals[0],0,0,0])  # fix a*d
    guards=[[int(k==j) for k in range(7)] for j,x in enumerate(vals) if x==0]
    guards.extend([int(k==j)-int(k==l) for k in range(7)]
                  for j,l in combinations(range(7),2) if vals[j]==vals[l])
    for pp in (101,103,107,109,113,127,131,137):
        if not all(Q(v).denominator%pp for r in rows for v in r):continue
        rr=[[Q(v).numerator*pow(Q(v).denominator,-1,pp)%pp for v in r] for r in rows]
        if rank_mod(pp,rr)==6 and all(rank_mod(pp,rr+[g])==7 for g in guards):
            return pp
    return None


def sqrtq(q):
    if q<0:
        return None
    a=isqrt(q.numerator);b=isqrt(q.denominator)
    return Q(a,b) if a*a==q.numerator and b*b==q.denominator else None


def evalquad(q,x):
    a,b,c=map(Q,q)
    return (a*x+b)*x+c


def roots(q):
    a,b,c=map(Q,q)
    if not a:
        return [(-c/b)] if b else []
    r=sqrtq(b*b-4*a*c)
    if r is None:
        return []
    return list({(-b+r)/(2*a),(-b-r)/(2*a)})


def decode_points(p,q,relations,U,Z):
    A=sqrtq(Z)
    if not A or not U:
        return
    B,C,D=U/A,q*A/U,p/A
    board=(A,B,C,D)
    if 0 in board:
        return
    if not all(sqrtq(x*y+1) is not None for x,y in combinations(board,2)):
        return
    ends=roots(r5quad(board,1))
    if len(ends)!=2 or 0 in ends:
        return
    for E,F in (ends,ends[::-1]):
        box=(*board,E,F)
        Q1,Q2=completion_quadratics(relations,box,1)
        candidates={x for x in roots(Q1) if evalquad(Q2,x)==0}
        for X in candidates:
            result=(*box,X)
            bad=[(j,k) for j,k in combinations(range(7),2)
                 if sqrtq(1+result[j]*result[k]) is None]
            if len(set(result))==7 and X:
                print('DECODE ordinary', U,Z,X,'bad',bad,result,flush=True)
                yield result,bad
            else:
                print('DECODE boundary',U,Z,X,'bad',bad,flush=True)


def return_points(i,U,Z):
    yield from decode_points(*controls(i)[:2],CLOSURES[i],U,Z)


def fibre_evaluator(poly):
    par=Pari()
    poly=S.Poly(poly,z,u).clear_denoms()[1].as_expr()
    coeffs=[[(j,int(c)) for (j,),c in S.Poly(v,u).terms()]
            for v in S.Poly(poly,z).all_coeffs()]
    top=max(j for coeff in coeffs for j,c in coeff)
    sieve=[]
    for p in (29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113):
        qs={x*x%p for x in range(p)}
        bad=set()
        for uu in range(p):
            vals=[sum(c*pow(uu,j,p) for j,c in terms)%p for terms in coeffs]
            if vals[0] and not any(
                sum(c*pow(zz,len(vals)-1-j,p) for j,c in enumerate(vals))%p==0 for zz in qs
            ):
                bad.add(uu)
        if bad:sieve.append((p,bad,[pow(d,-1,p) if d else 0 for d in range(p)]))
    def evaluate(qq):
        nu,den=qq.numerator,qq.denominator
        if any(den%p and nu*inv[den%p]%p in bad for p,bad,inv in sieve):
            return None
        powers=[den**j for j in range(top+1)]
        scaled=[nu**j*powers[top-j] for j in range(top+1)]
        f=par.Pol([sum(c*scaled[j] for j,c in terms) for terms in coeffs])
        if not f:
            raise ValueError(f'Identically zero fibre at {qq}')
        return [Q(str(x)) for x in par.nfroots(None,f)] if f.poldegree()>0 else []
    return evaluate


def fibres(poly,bound):
    evaluate=fibre_evaluator(poly)
    for den in range(1,bound+1):
        for nu in range(-bound,bound+1):
            if nu and gcd(nu,den)==1:
                qq=Q(nu,den)
                yield qq,evaluate(qq)


def main():
    pa=ArgumentParser(description=__doc__)
    pa.add_argument('variant',choices=VARIANTS)
    pa.add_argument('--height',type=int)
    args=pa.parse_args()
    i=VARIANTS.index(args.variant)
    P,Q0,U0,Z0=controls(i)
    weak=VALUES[i]
    assert all(sqrtq(1+a*b) for a,b in combinations(weak,2))
    assert all(not evalquad(q,weak[-1]) for q in completion_quadratics(CLOSURES[i],weak,1))
    rank_prime=jac_slice(i)
    assert rank_prime is not None
    print('products and weak coordinates',P,Q0,U0,Z0,'slice Jacobian certificate',rank_prime,flush=True)
    cache=Path('closure_'+args.variant+'.txt')
    if cache.exists():
        found=[S.sympify(line,locals={'u':u,'z':z}) for line in cache.read_text().splitlines()]
    else:
        all_factors=norm_poly(i)
        found=[]
        for f,h in all_factors:
            on_seed=f.subs({u:S.Rational(U0),z:S.Rational(Z0)})==0
            print('factor',S.degree(f,u),S.degree(f,z),'multiplicity',h,'at weak seed',on_seed,flush=True)
            if on_seed:found.append(f)
        cache.write_text('\n'.join(map(str,found))+'\n')
    assert found
    for pol in found:
        print('retained bidegree',S.degree(pol,u),S.degree(pol,z),flush=True)
        if args.height:
            counts=Counter()
            for U,Zs in fibres(pol,args.height):
                counts['fibres']+=1
                if Zs is None:
                    counts['local square rejected']+=1
                    continue
                for Z in Zs:
                    counts['rational quotient points']+=1
                    for _ in return_points(i,U,Z): counts['ordinary decoding']+=1
            print(dict(counts),flush=True)


if __name__=='__main__':
    main()
