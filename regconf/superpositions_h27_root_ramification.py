"""Branch counts for the last H27 scale character by norm Newton polygons."""
from collections import Counter
from fractions import Fraction
from functools import cache

from cypari2 import Pari
from cypari2.handle_error import PariError
import sympy as S

from superpositions_closure import u,z
from superpositions_genus import fibre
from superpositions_h27_closures import as_fraction
from superpositions_h27_more import models
from superpositions_last_edge import factor_index
from superpositions_weak import square


GENUS={(568,5,5):4,(568,6,5):6,(562,5,8):7,(598,8,8):5,(598,9,9):8}


def norm_coefficients(par,f,n,d,W):
    degree=int(f.poldegree(W))
    nominal=max(int(n.poldegree(W)),int(d.poldegree(W)))
    lc=f.pollead(W)
    values=[]
    for i in range(degree+1):
        polynomial=n-i*d
        val=0 if not polynomial else f.polresultant(polynomial,W)*lc**(nominal-int(polynomial.poldegree(W)))
        values.append(val)
    X=par('scale_norm_coordinate')
    norm,basis=par(0),par(1)
    for i in range(degree+1):
        norm+=values[0]*basis
        basis=basis*(X-i)/(i+1)
        values=[v-w for v,w in zip(values[1:],values)]
    assert norm.poldegree(X)==degree
    return [norm.polcoef(i,X) for i in range(degree+1)]


def polygon(coeffs,T,place):
    records=[]
    for i,c in enumerate(coeffs):
        if not c:
            continue
        if place is None:
            v=int(c.denominator().poldegree(T)-c.numerator().poldegree(T))
        else:
            v=int(c.valuation(place))
        while len(records)>1:
            (j,w),(k,x)=records[-2:]
            if (v-x)*(k-j)>(x-w)*(i-k):
                break
            records.pop()
        records.append((i,v))
    return [(Fraction(v-w,j-i),j-i) for (i,v),(j,w) in zip(records,records[1:])]


def odd_counts(indices, slopes):
    vals,widths=zip(*slopes)

    @cache
    def distribute(i,remaining):
        if i==len(indices):
            return {0} if not any(remaining) else set()
        e=indices[i]
        out=set()
        for j,(v,n) in enumerate(zip(vals,remaining)):
            if e<=n and (v*e).denominator==1:
                take=(*remaining[:j],n-e,*remaining[j+1:])
                out.update(q+int(v*e)%2 for q in distribute(i+1,take))
        return out

    return distribute(0,widths)


def algebraic_indices(par,f,T,W,place,discr):
    degree=int(f.poldegree(W))
    if discr<=1:
        return [1]*degree if not discr else [2]+[1]*(degree-2)
    residue=par.Mod(T,place)
    g=f.subst(T,residue)
    if g.poldegree(W)==degree:
        multi=par.gcd(g,g.deriv(W))
        k=int(multi.poldegree(W))
        if k==1:
            return [2]+[1]*(degree-2) if discr%2 else [1]*degree
    raise ValueError(f'Unresolved algebraic projection at {place}')


def separate_special(par,tag,f,n,d,T,W,place,slopes,t0,records):
    """Add an even divisor in w to separate the remaining mixed fibres."""
    if t0==-1 and tag in ((568,5,5),(598,9,9)):
        w0=par('1/4' if tag[0]==568 else '-1/2')
        assert str(w0) in {p[0] for _,e,_,p in records if e==2}
        moved=polygon(norm_coefficients(par,f,n*(W-w0)**10,d,W),T,place)
        # The unique index-two place moves by +5. Other finite places stay
        # fixed and the simple pole, when present, moves by -10.
        top,width=max(moved)
        assert width==2 and top>=5
        value=top-5
        return {sum(w for v,w in slopes if int(v)%2) - 2*(int(value)%2)}
    if t0=='infty' and tag==(598,9,9):
        assert [(q,e) for q,e,_,_ in records]==[(1,1),(2,1),(2,2),(4,2)]
        moved=polygon(norm_coefficients(par,f,n*W**10,d,W),T,place)
        # The index-two places move by +5 over w=0 and by -5 at the poles.
        # The three finite nonzero index-one places remain in the middle.
        central=sum(w for v,w in moved if -3<=v<=-2)
        assert central==3
        return {sum(w for v,w in moved if v==-3)}
    if str(T)=='r_product':
        if t0==-S.Rational(1,2) and tag in ((562,18,5),(598,14,5),(598,18,7)):
            assert [p[:2] for _,e,_,p in records if e==2]==[('-8/9','1/2')]
            weight,shift=(W+par('8/9'))**10,5
        elif t0==S.Rational(1,2) and tag==(567,10,5):
            assert [p[:2] for _,e,_,p in records if e==2]==[('0','1')]
            weight,shift=W**10,10
        elif t0==0 and tag==(598,18,7):
            assert all(p[:7]==('-1','2','1','1','-2','1','3') for _,e,_,p in records if e==2)
            weight,shift=(W+1-T**2+2*T**3-3*T**4)**10,45
        else:
            return None
        # Exactly one index-two place is isolated in the highest segment.
        moved=polygon(norm_coefficients(par,f,n*weight,d,W),T,place)
        top,width=max(moved)
        assert width==2 and top>=shift
        value=top-shift
        return {sum(w for v,w in slopes if int(v)%2)-2*(int(value)%2)}
    return None


def residue_at_smooth_point(par,f,a2,T,W,t,w,s):
    F=lambda g,x,y:g.subst(T,x).subst(W,y)
    if F(f.deriv(W),t,w):
        dx,dy,df=t+s,w,f.deriv(W)
        for _ in range(6):
            dy-=F(f,dx,dy)/F(df,dx,dy)
    elif F(f.deriv(T),t,w):
        dx,dy,df=t,w+s,f.deriv(T)
        for _ in range(6):
            dx-=F(f,dx,dy)/F(df,dx,dy)
    else:
        return None
    value=F(a2.numerator(),dx,dy)/F(a2.denominator(),dx,dy)
    if not value:
        return None
    x=par('series_at_boundary')
    order=int(value.valuation(x))
    return order,as_fraction(value.polcoef(order,x))


def rational_rooted_boundary(par,tag,f,a2,T,W):
    x=par('series_at_boundary')
    s=x+par('O(series_at_boundary^48)')
    found=[]
    for t0 in ['1','-1','0','1/2','1/3','1/4','2','-2','-3','2/3']:
        t=par(t0)
        h=f.subst(T,t)
        if not h or h.poldegree(W)<=0:
            continue
        for w in par.nfroots(None,h):
            try:
                result=residue_at_smooth_point(par,f,a2,T,W,t,w,s)
            except (PariError,ValueError,ZeroDivisionError,TypeError):
                continue
            if result is None:
                continue
            valuation,lead=result
            if valuation%2 or square(lead):
                found.append((str(t),str(w),valuation,str(lead)))
    print(tag,'rational full-root boundary places above smooth quotient points',found,flush=True)


def ramification(par,tag,f,a2,T,W,genus=None):
    genus=GENUS[tag] if genus is None else genus
    n,d=a2.numerator(),a2.denominator()
    coeffs=norm_coefficients(par,f,n,d,W)
    places={}
    for q in (coeffs[0],coeffs[-1],*(c.denominator() for c in coeffs if c)):
        places.update(factor_index(par,q))
    ds=factor_index(par,f.poldisc(W))
    F=S.sympify(str(f),locals={str(T):u,str(W):z})
    ordered=[(place,int(place.poldegree(T))) for place,_ in places.values()]+[(None,1)]
    bounds=[0,0]
    for place,degree in ordered:
        slopes=polygon(coeffs,T,place)
        if all(v==0 for v,_ in slopes):
            continue
        if degree==1:
            t0='infty' if place is None else S.Rational(str(-place.polcoef(0)/place.polcoef(1)))
            data=fibre(F,int(f.poldegree(W)),t0)
            multiplicity=Counter()
            for amount,e,known,_ in data:
                assert known
                multiplicity[e]+=amount
            assert all(q%e==0 for e,q in multiplicity.items())
            indices=sorted((e for e,q in multiplicity.items() for _ in range(q//e)),reverse=True)
        else:
            indices=algebraic_indices(par,f,T,W,place,ds.get(str(place),(None,0))[1])
        odd=odd_counts(indices,slopes)
        assert odd
        if len(odd)>1 and degree==1:
            odd=separate_special(par,tag,f,n,d,T,W,place,slopes,t0,data) or odd
        bounds[0]+=degree*min(odd)
        bounds[1]+=degree*max(odd)
        if max(odd):
            print(tag,'base',str(place) if degree==1 else f'degree {degree}',
                  'indices',indices,'slopes',slopes,'possible odd',sorted(odd),flush=True)
    if bounds[0]:
        print(tag,'scale branch bounds',bounds,'rooted genus bounds',
              [2*genus-1+Fraction(x,2) for x in bounds],flush=True)
    else:
        print(tag,'scale branch bounds',bounds,'genus in split case',genus,flush=True)
    rational_rooted_boundary(par,tag,f,a2,T,W)


def main():
    par=Pari()
    par.default('nbthreads',1)
    par.allocatemem(96*1024**2,512*1024**2,silent=True)
    T=par('h27t')
    W=par.varhigher('h27w')
    A=par.varhigher('h27a2')
    for tag,f,a2,_ in models(par,T,W,A):
        if tag in GENUS:
            ramification(par,tag,f,a2,T,W)


if __name__=='__main__':
    main()
