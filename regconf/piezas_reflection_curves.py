"""Guarded reflected Piezas models and explicit root certificates."""
from argparse import ArgumentParser
from itertools import combinations
from math import prod


PAIRS = tuple(combinations(range(7), 2))
BITS = {e: 1 << i for i,e in enumerate(PAIRS)}
ORBS = ((1,2),(3,4),(5,6))
BOARD = (2,4,5,6)
FIFTHS = (1,3)
R5S = ((1,2,4,5,6),(2,3,4,5,6))
MATCHES = {'I': ((2,4),(5,6)), 'II': ((2,5),(4,6))}


def elementary(xs,n):
    return sum(prod(group) for group in combinations(xs,n))


def r5(xs):
    return (sum(xs)-prod(xs))**2-4*(1+elementary(xs,2)+elementary(xs,4))


def explicit_model(which):
    import sympy as sy

    t,*rr=sy.symbols('t r1 r2 r3')
    tau=2*t/(1-t*t)
    reps=[(r*r-1)/tau for r in rr]
    vals=(tau,*(v for r,x in zip(rr,reps) for v in (x,(tau-x)/(r*r))))
    fractions=[x.as_numer_denom() for x in vals]

    def quintuple(block):
        fr=[fractions[i] for i in block]
        den=prod(y for x,y in fr)

        def sym_numer(k):
            return sum(prod(fr[j][0 if j in members else 1] for j in range(5))
                       for members in combinations(range(5),k))

        return (sym_numer(1)-sym_numer(5))**2 - 4*den*(den+sym_numer(2)+sym_numer(4))

    (a,b),(c,d)=MATCHES[which]
    pa,pd=fractions[a][0]*fractions[b][0],fractions[a][1]*fractions[b][1]
    qa,qd=fractions[c][0]*fractions[d][0],fractions[c][1]*fractions[d][1]
    pie=(pa*qa-pd*qd)**2 - 4*pd*qd*(pd+pa)*(qd+qa)
    guard=prod(y for x,y in fractions)*prod(x for x,y in fractions)
    for (xa,da),(xb,db) in combinations(fractions,2):
        guard*=(xa*db-xb*da)*(da*db+xa*xb)
    guard*=(pa*qa-pd*qd)
    return (t,*rr), vals, (*(quintuple(b) for b in R5S),pie), guard


def make_certificate(vals, r0, K, which, div, equal, requested=None):
    """Return requested root products from honest multiplication identities."""
    sq={e: 1+vals[e[0]]*vals[e[1]] for e in PAIRS}
    pivots={}
    tx=vals[0]

    def edge(i,j):
        return BITS[tuple(sorted((i,j)))]

    def factor(mask):
        return prod(sq[e] for e in PAIRS if mask&BITS[e])

    def row(mask, r):
        assert equal(r*r, factor(mask)), ('witness input',mask)
        while mask:
            pivot=mask.bit_length()-1
            if pivot not in pivots:
                pivots[pivot]=(mask,r)
                return
            m,b=pivots[pivot]
            r=div(r*b,factor(mask&m))
            mask^=m

    for i,j in ORBS:
        row(edge(0,i)^edge(0,j),K)
    if r0 is not None:
        for (i,j),rr in zip(ORBS,r0):
            row(edge(0,i),rr)
            row(edge(0,j),div(K,rr))
    for (a,b),(c,d) in combinations(ORBS,2):
        spokes=edge(0,a)^edge(0,c)
        row(edge(a,c)^edge(b,d)^spokes,K*sq[a,c])
        n=1+tx*(vals[a]+vals[c])-vals[a]*vals[c]
        row(edge(a,d)^edge(b,c)^spokes,n)
    for matching in MATCHES[which]:
        block=(*matching,*FIFTHS)
        a,b,c,d=block
        for j,k,l in ((b,c,d),(c,b,d),(d,b,c)):
            row(edge(a,j)^edge(k,l),div(vals[a]+vals[j]-vals[k]-vals[l],2))
        v,w,y,u=(vals[i] for i in block)
        row(edge(a,b)^edge(a,c)^edge(b,c),div(u-v-w-y-2*v*w*y,2))
    for block in R5S:
        for d,e in combinations(block,2):
            a,b,c=(i for i in block if i not in (d,e))
            r,s,t,u,v=(vals[i] for i in (a,b,c,d,e))
            mask=edge(a,b)^edge(a,c)^edge(b,c)^edge(d,e)
            row(mask,div(r*s*t*u*v+2*r*s*t+r+s+t-u-v,2))
        for i in block:
            quad=[k for k in block if k!=i]
            entries=[vals[k] for k in quad]
            A=prod(entries)
            N=sum(entries)*(A+1)+2*elementary(entries,3)
            row(sum(edge(a,b) for a,b in combinations(quad,2)),div((A-1)**2*vals[i]-N,2))
    if requested is None:
        assert len(pivots)==21
        requested=list(BITS.values())
    roots={}
    for goal in requested:
        mask=goal
        r=1
        while mask:
            m,b=pivots[mask.bit_length()-1]
            r=div(r*b,factor(mask&m))
            mask^=m
        # The reduction multiplies squared weights by the new edge product divided by the old one.
        r=div(1,r)
        assert equal(r*r,factor(goal)), ('requested square product',goal)
        roots[goal]=r
    return roots


def verify_symbolically():
    import sympy as s

    a,b,c,d,e,p,q,h,j=s.symbols('a b c d e p q h j')
    alpha=a*b*c*d-1
    xs=(a,b,c,d,e)
    N=(a+b+c+d)*(a*b*c*d+1)+2*elementary(xs[:4],3)
    assert s.expand(((alpha*alpha*e-N)/2)**2-prod(1+x*y for x,y in combinations(xs[:4],2))
                    -alpha**2*r5(xs)/4)==0
    assert s.expand(r5(xs)-(a*b*c*d*e+2*a*b*c+a+b+c-d-e)**2
                    +4*(1+a*b)*(1+a*c)*(1+b*c)*(1+d*e))==0
    r4=(a+b-c-d)**2-4*(1+a*b)*(1+c*d)
    assert s.expand((d-a-b-c-2*a*b*c)**2-4*(1+a*b)*(1+a*c)*(1+b*c)-r4)==0
    L=(p*q-1)**2; P=L-4*(1+p)*(1+q)
    assert s.expand((1+2*p+p*q)**2-(1+p)*L+p*P)==0
    sum_num=2*(h*(1+2*q+p*q)+j*(1+2*p+p*q))
    assert s.expand(L*h-sum_num-2*(1+2*p+p*q)*(h-j)-h*P)==0
    print('Exact R4/R5 and Piezas induced-block coefficient identities passed.')


def finite_samples(which, prime):
    p=prime
    sq={i*i%p:i for i in range((p+1)//2)}
    matching=MATCHES[which]
    for tau in range(1,(p+1)//2):
        K=sq.get((1+tau*tau)%p)
        if not K:
            continue
        spokes={i:sq[(1+tau*i)%p] for i in range(1,p)
                if tau!=i and (1+tau*i)%p in sq and (1+tau*i)%p}
        refl={x:(tau-x)*pow(1+tau*x,-1,p)%p for x in spokes}
        for E,F in refl.items():
            if E>=F or F not in spokes:
                continue
            for B in spokes:
                if B in (E,F):
                    continue
                q=E*F%p if which=='I' else B*E%p
                c2=q*q%p; c1=-(6*q+4); c0=-(4*q+3)
                dis=sq.get((c1*c1-4*c2*c0)%p)
                if dis is None:
                    continue
                inv=pow(2*c2,-1,p)*pow(B if which=='I' else F,-1,p)%p
                for D in {(-c1+dis)*inv%p,(-c1-dis)*inv%p}:
                    if D not in refl:
                        continue
                    A,C=refl[B],refl[D]
                    vals=(tau,A,B,C,D,E,F)
                    if len(set(vals))!=7 or 0 in vals or any((1+x*y)%p==0 for x,y in combinations(vals,2)):
                        continue
                    if any(r5([vals[i] for i in block])%p for block in R5S):
                        continue
                    # All constraints used to reach here are the spoke chart, guard and the three equations.
                    assert all((1+x*y)%p in sq for x,y in combinations(vals,2))
                    def div(a,b): return a*pow(b,-1,p)%p
                    make_certificate(vals, [spokes[x] for x in (A,C,E)], K, which, div,
                                     lambda a,b: (a-b)%p==0)
                    if which=='II':
                        related=[BITS[0,1]^BITS[0,3], BITS[0,1]^BITS[0,5]]
                        make_certificate(vals,None,K,which,div,lambda a,b:(a-b)%p==0,related)
                    yield vals


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--model',choices=('I','II'))
    parser.add_argument('--finite',action='store_true')
    args=parser.parse_args()
    if args.model:
        variables, vals, equations, guard = explicit_model(args.model)
        print('Variables', variables)
        print('Values', vals)
        print('Equations', equations)
        print('Saturation generator, plus u*guard-1', guard)
    elif args.finite:
        for variant in ('I','II'):
            counts=[]
            for p in (43,59,67,79,101,127,151,181,211,251):
                count=len(set(finite_samples(variant,p)))
                counts.append((p,count))
                print(variant,p,count,flush=True)
            print('Ordinary tested',variant,sum(n for _,n in counts), flush=True)
    else:
        verify_symbolically()
