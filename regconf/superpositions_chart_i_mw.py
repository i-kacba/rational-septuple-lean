"""Sieve large Mordell–Weil boxes on the fixed Chart I curve."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import gcd, isqrt

from cypari2 import Pari
import sympy as S

from superpositions_closure import controls, fibre_evaluator, return_points, sqrtq, u, z
from superpositions_kummer import Fpoly


def mod(q,p):
    return q.numerator*pow(q.denominator,-1,p)%p


def rational(value):
    return Fraction(int(value.numerator()),int(value.denominator()))


def point_mod(point,p):
    x,y=map(rational,point)
    if x.denominator%p==0:
        return None
    return mod(x,p),mod(y,p)


def mod_add(left,right,a2,a4,p):
    if left is None:
        return right
    if right is None:
        return left
    x,y=left
    v,w=right
    if x==v:
        if (y+w)%p==0:
            return None
        slope=(3*x*x+2*a2*x+a4)*pow(2*y%p,-1,p)%p
    else:
        slope=(w-y)*pow((v-x)%p,-1,p)%p
    xx=(slope*slope-a2-x-v)%p
    return xx,(slope*(x-xx)-y)%p


def evaluate_mod(coeffs,x,p):
    v=0
    for c in coeffs:
        v=(v*x+c)%p
    return v


def allowed_points(coeffs,par,m,p):
    Y=par('z_reduction')
    squares={v*v%p for v in range(p)}

    @cache
    def allowed(x):
        if x is None or x==0:
            return True
        if (1+x)%p not in squares or (1+m*pow(x,-1,p))%p not in squares:
            return False
        reduced=[evaluate_mod(row,x,p) for row in coeffs]
        if not reduced[0]:
            return True  # the z-coordinate may have a pole at p
        root_poly=par.Pol(reduced,Y)
        return any(int(par.lift(r)) in squares for r in par.polrootsmod(root_poly,p))

    return allowed


def filter_for_prime(coeffs,par,M,gens,bound,p):
    m=mod(M,p)
    a2,a4=(1+m)%p,m
    allowed=allowed_points(coeffs,par,m,p)

    def orbit(base):
        steps=[None]
        cur=base
        while cur is not None:
            steps.append(cur)
            cur=mod_add(cur,base,a2,a4,p)
        return steps

    g1,g2,g3=(orbit(point_mod(G,p)) for G in gens)
    torsion=(None,(0,0),(p-1,0),((-m)%p,0))
    index_masks=[0]*len(g3)
    for bit,n in enumerate(range(-bound,bound+1)):
        index_masks[n%len(g3)]|=1<<bit

    @cache
    def mask_at(point):
        answer=0
        for index,t in enumerate(g3):
            total=mod_add(point,t,a2,a4,p)
            if allowed(None if total is None else total[0]):
                answer|=index_masks[index]
        return answer

    @cache
    def lookup(i,j,t):
        point=mod_add(g1[i],g2[j],a2,a4,p)
        return mask_at(mod_add(point,torsion[t],a2,a4,p))

    def filt(i,j,t):
        return lookup(i%len(g1),j%len(g2),t)

    return filt


def tokens(bound,filters):
    full=(1<<(2*bound+1))-1
    nonnegative=full ^ ((1<<bound)-1)
    for i in range(bound+1):
        for j in range(0 if i==0 else -bound,bound+1):
            for t in range(4):
                mask=nonnegative if i==j==0 else full
                for filt in filters:
                    mask&=filt(i,j,t)
                    if not mask:
                        break
                while mask:
                    bit=mask&-mask
                    mask^=bit
                    yield i,j,bit.bit_length()-bound-1,t


def run(bound):
    P,Q,*_=controls(0)
    M=P*Q
    par=Pari()
    par.default('nbthreads',1)
    E=par.ellinit([0,str(1+M),0,str(M),0])
    rank=par.ellrank(E)
    assert int(rank[0])==int(rank[1])==3 and len(rank[3])==3
    gens=rank[3]
    print('Rank',rank[:2],'generators reported by PARI',gens,flush=True)
    torsion=(par('[0]'),par('[0,0]'),par('[-1,0]'),par(f'[{str(-M)},0]'))
    F=Fpoly('I')
    coeffs=[[int(c) for c in S.Poly(f,u).all_coeffs()] for f in S.Poly(F,z).all_coeffs()]
    primes=[p for p in map(int,S.primerange(29,233))
            if M.denominator%p and M.numerator%p and (M.numerator-M.denominator)%p]
    filters=[filter_for_prime(coeffs,par,M,gens,bound,p) for p in primes]
    post_filters=[(p,allowed_points(coeffs,par,mod(M,p),p))
                  for p in map(int,S.primerange(233,997)) if M.denominator%p]
    print('Box',bound,'good reduction primes',primes,flush=True)
    evaluate=fibre_evaluator(F)

    @cache
    def multiple(i,n):
        return par.ellmul(E,gens[i],n)

    examined,exact_fibres=0,0
    unique=set()
    quotient=set()
    ordinary=[]
    for i,j,k,t in tokens(bound,filters):
        examined+=1
        A=torsion[t]
        for h,n in enumerate((i,j,k)):
            A=par.elladd(E,A,multiple(h,n))
        if len(A)==1:
            continue
        U=rational(A[0])
        if U in unique:
            continue
        unique.add(U)
        if U in (0,-1,-M) or sqrtq(1+U) is None or sqrtq(1+M/U) is None:
            continue
        if any(U.denominator%p and not allowed(mod(U,p)) for p,allowed in post_filters):
            continue
        exact_fibres+=1
        for Z in evaluate(U) or ():
            print('Quotient',U,Z,'from coefficients',(i,j,k,t),flush=True)
            quotient.add((U,Z))
            ordinary.extend(return_points(0,U,Z))
    print('surviving coefficient combinations',examined,'distinct u',len(unique),'exact fibres',exact_fibres,
          'quotient points',len(quotient),'ordinary decodes',ordinary,flush=True)


def search_height(height):
    """Cover every rational u of the given height that has both cross roots."""
    P,Q,*_=controls(0)
    M=P*Q
    m,n=M.numerator,M.denominator
    evaluate=fibre_evaluator(Fpoly('I'))
    cross,second,exact=0,0,0
    points=set()
    for d in range(1,isqrt(height)+1):
        b=d*d
        for s in range(1,isqrt(height+b)+1):
            a=s*s-b
            if not a or gcd(s,d)!=1:
                continue
            cross+=1
            top,bottom=n*a+m*b,n*a
            if bottom<0:
                top,bottom=-top,-bottom
            if top<=0:
                continue  # 1+M/u=0 makes the fifths coincide
            common=gcd(top,bottom)
            top,bottom=top//common,bottom//common
            if isqrt(top)**2!=top or isqrt(bottom)**2!=bottom:
                continue
            second+=1
            U=Fraction(a,b)
            roots=evaluate(U)
            if roots is None:
                continue
            exact+=1
            for Z in roots:
                print('Quotient',U,Z,flush=True)
                points.add((U,Z))
                list(return_points(0,U,Z))
    print('height',height,'first cross root',cross,'both roots',second,
          'exact fibres',exact,'quotient points',len(points),flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int)
    parser.add_argument('--height',action='store_true')
    args=parser.parse_args()
    (search_height if args.height else run)(args.bound)
