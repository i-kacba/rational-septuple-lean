"""Fraction-free coordinate planes on the nested surfaces; x and y are the two free parameters."""
from functools import reduce
from itertools import combinations
import json
import sys
from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx
from four_factored_resultant import irreducible_factors


def fraction(n,d):
    g=n.gcd(d)
    if not g:raise ArithmeticError('zero pair')
    return n//g,d//g


def sym(board,one):
    e=[one]
    for n,d in board:e=[a*d+b*n for a,b in zip(e+[0],[0]+e)]
    return e


def fifth(board,one):
    d,e,f,g,h=sym(board,one)
    q=[(d-h)**2,-2*((d+h)*e+2*d*g),e*e-4*d*(d+f+h)]
    content=reduce(lambda a,b:a.gcd(b),q)
    return [a//content for a in q]


def roots(board,one):
    d,e,_,g=sym(board,one)
    z=one
    for (n,v),(m,w) in combinations(board,2): z*=v*w+n*m
    root=z.sqrt()
    assert root*root==z
    return [fraction(e+2*g+sign*2*root,d) for sign in (-1,1)]


def solve(which,value,prime=0):
    names=('x','y') if which!='generic' else ('a','r','k')
    ctx=nmod_mpoly_ctx.get(names,prime) if prime else fmpz_mpoly_ctx.get(names)
    one=ctx.constant(1)
    if which=='generic':a,r,k=ctx.gens()
    else:
        x,y=ctx.gens();v=one*value
        a,r,k={'a':(v,x,y),'r':(x,v,y),'k':(x,y,v)}[which]
    P=r*r-1
    t,d=fraction(k*k+P-2*a*k,k*k-P)
    s=r*t+a*d+k*(t-d)
    core=[(a,one),fraction(P,a),fraction(s*s-d*d,a*d*d),fraction(t*t-d*d,a*d*d)]
    z,b,c=fifth(core,one)
    assert not c
    core.append(fraction(-b,z))
    for sign,F in zip((-1,1),roots([core[i] for i in (0,1,4)],one)):
        board=[*core,F]
        for key,parents in [('560,567,595,607,613',((0,2,3,5),(1,2,4,5))),
                            ('560,567,595,600,609',((0,1,2,5),(0,3,4,5)))]:
            (u,v,w),(d,e,f)=[fifth([board[i] for i in parent],one) for parent in parents]
            C=u*f-d*w;B=u*e-d*v
            raw=C*C-B*(v*f-e*w)
            guards=[g for n,dn in board for g in (n,dn)]
            for (n,dn),(m,dm) in combinations(board,2):guards.extend([n*dm-m*dn,n*m+dn*dm])
            # At infinity both leading coefficients vanish. The finite common
            # root of the two quadratics is -C/B whenever B does not vanish.
            removed=[]
            for g in guards:
                while True:
                    h=raw.gcd(g)
                    if h.is_constant():break
                    raw//=h
                    removed.append(list(map(int,h.degrees())))
            print('remaining',key,sign,raw.degrees(),len(raw.to_dict()),file=sys.stderr,flush=True)
            result=[]
            for g,m in (raw.factor()[1] if prime else irreducible_factors(raw)):
                reason=None
                if not B%g:
                    if C%g:reason='infinite common root only'
                else:
                    if not C%g:reason='seventh entry zero'
                    for j,(n,dn) in enumerate(board):
                        if not (C*dn+B*n)%g:reason=f'collision with {j}'
                        if not (B*dn-C*n)%g:reason=f'zero edge to {j}'
                result.append(dict(f=str(g),m=int(m),deg=list(map(int,g.degrees())),guard=reason))
            print(json.dumps(dict(row=key,axis=which,value=value,prime=prime,sign=sign,factors=result,
                                  cleared_guards=removed)),flush=True)


if __name__=='__main__':solve(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 0)
