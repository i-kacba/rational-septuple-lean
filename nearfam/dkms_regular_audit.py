from itertools import combinations, product
from fractions import Fraction as F
from math import prod
from collections import Counter

from piezas_last import regular5_entries, four_entry, pairs_root
from scout_formulas import sqrtq, is_sq
from cypari2 import Pari, PariError

P=Pari()
C=P('dkms_r2'); B=P('dkms_r1'); A=P('dkms_r0'); x=P('dkms_x')


def model(core,prime):
    assert prime is None or prime>2
    X=x if prime is None else P.Mod(1,prime)*x
    def coerce(a):
        value=P(str(a))
        return value if prime is None else P.Mod(value,prime)
    a,b,c=values=list(map(coerce,core))
    assert len(set(values))==3 and all(values)
    D0=A*A-(1+a*X)
    D1=P.Mod(1,D0)*(B*B-(1+b*X))
    D2=P.Mod(P.Mod(1,D0),D1)*(C*C-(1+c*X))
    def embed(z):
        return P.Mod(P.Mod(P.Mod(z,D0),D1),D2)
    rs={ij:embed(coerce(sqrtq(1+core[ij[0]]*core[ij[1]]))) for ij in combinations(range(3),2)}
    roots=(embed(A),P.Mod(P.Mod(B,D1),D2),P.Mod(C,D2))
    rs.update(((i,3),r) for i,r in enumerate(roots))
    vals=list(map(embed,(*values,X)))
    for sign in (1,-1):
        z=regular5_entries(vals,rs,tuple(range(4)),sign)
        for j,r in pairs_root(rs,tuple(range(4)),sign,vals).items():
            rs[(j,len(vals))]=r
        vals.append(z)
    a,b,c,d,e,f=vals
    rs[4,5]=(a*b*c*e*f+2*a*b*c+a+b+c-e-f)/(2*rs[0,1]*rs[0,2]*rs[1,2])
    assert all(rs[i,j]**2==1+vals[i]*vals[j] for i,j in rs)
    return vals,rs,embed,roots,(1+a.liftall()*X)*(1+b.liftall()*X)*(1+c.liftall()*X)


def norm_support(z,embed,roots,base_branch):
    unit=P.Mod(1,base_branch.pollead(x).mod())
    poly=unit*z.liftall()
    masks=[(mask,poly.polcoef(mask[0],A).polcoef(mask[1],B).polcoef(mask[2],C)) for mask in product(range(2),repeat=3)]
    monomials=[(mask,embed(q)*prod(w for w,m in zip(roots,mask) if m)) for mask,q in masks if q]
    signs={tuple(sum(k*j for k,j in zip(mask,flips))%2 for mask,_ in monomials) for flips in product(range(2),repeat=3)}
    N=prod(sum((-1)**k*q for k,(mask,q) in zip(v,monomials)) for v in signs).liftall()*unit
    N=N.polcoef(0,A).polcoef(0,B).polcoef(0,C)
    if N==0:
        return []
    result=[]
    for v in (N.numerator(),N.denominator()):
        if v.poldegree(x)<=0:
            continue
        result.extend(z.poldegree(x) for z,e in zip(*P.factor(v)) if e%2 and P.gcd(z,base_branch).poldegree(x)==0)
    return result


def audit(core,prime):
    vs,rs,embed,roots,branch=model(core,prime)
    count=Counter(); out=[]
    for m in (3,4):
        for I in combinations(range(6),m):
            for sign in (1,-1):
                if m==4 and prod(vs[i] for i in I)==1:
                    count['pole']+=1; continue
                z=(four_entry if m==3 else regular5_entries)(vs,rs,I,sign)
                if not z or z in vs:
                    count['degenerate']+=1; continue
                vals=[norm_support(F,embed,roots,branch) for j in range(6) if j not in I and (F:=1+z*vs[j])]
                g=sum(bool(v) for v in vals)
                count[g]+=1
                if g<2:
                    out.append((m,I,sign,vals))
    print('prime',prime,'audit',count,'unresolved',out,flush=True)


if __name__=='__main__':
    controls=[(F(15,14),F(-16,21),F(7,6)),(F(3780,73),F(26645,252),F(7,13140)),(F(30464,2223),F(22815,5168),F(361,7956))]
    for core in controls:
        assert all(is_sq(1+x*y) for x,y in combinations(core,2))
        print('DKMS triple',core,flush=True)
        for p in (101,211):
            try:
                audit(core,p)
            except (PariError,AssertionError) as failure:
                print('prime skipped',p,str(failure)[:100],flush=True)
