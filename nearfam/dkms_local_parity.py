"""Compute all odd valuations of tested functions on the good reduction of the DKMS root curve."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from collections import Counter

from dkms_regular_audit import P,A,B,C,x,model
from piezas_last import four_entry, regular5_entries

loc=P('dkms_uniformizer')


def mono(q):
    return q/q.pollead(x)


def places(q):
    if q.poldegree(x)>0:
        return {mono(g) for g in P.factor(q)[0]}
    return set()


def coefficients(z,embed,roots,prime):
    unit=P.Mod(1,prime)
    q=unit*z.liftall()
    monom=[]
    for mask in product(range(2),repeat=3):
        f=q.polcoef(mask[0],A).polcoef(mask[1],B).polcoef(mask[2],C)
        if f:
            monom.append((mask,f))
    embed_values=[embed(f)*prod(root for flag,root in zip(mask,roots) if flag) for mask,f in monom]
    signs=[tuple(sum(r*b for r,b in zip(S,mask))%2 for mask,_ in monom) for S in product(range(2),repeat=3)]
    N=prod(sum((-1)**b*d for b,d in zip(S,embed_values)) for S in set(signs)).liftall()*unit
    assert N and N.poldegree(A)==N.poldegree(B)==N.poldegree(C)==0
    return monom,N.polcoef(0,A).polcoef(0,B).polcoef(0,C),len(set(signs))


def val(q,p):
    if p is None:
        return int(q.denominator().poldegree(x)-q.numerator().poldegree(x))
    return sum(sgn*int(e) for sgn,g in ((1,q.numerator()),(-1,q.denominator()))
               if g.poldegree(x)>0 for f,e in zip(*P.factor(g)) if mono(f)==p)


def bound(monomials,support,ram):
    return min(ram*val(q,support)+sum(mask)*(-1 if support is None else 0) for mask,q in monomials)


def all_local_val(monom,N,num_conj,p,prime,ell,base_factors):
    rv=2 if p is None or p in base_factors else 1
    fo=1 if p is None else int(p.poldegree(x))
    k=P.ffgen(P.ffinit(prime,2*fo),'dkms_ff')
    one=k/k
    if p is not None:
        a0=P.polrootsmod(p,k)[0]
    else:
        a0=None
    full_norm_v=val(N,p)*(8//num_conj)
    minval=bound(monom,p,rv)
    prec=max(18,full_norm_v-(8//rv-1)*minval+10, 2-2*minval)
    while prec<=512:
        e=P(f'dkms_uniformizer+O(dkms_uniformizer^{prec})')
        X=(one/e**2 if p is None else a0+one*e**rv)
        vv=[P.subst(f,x,X) for _,f in monom]
        rr=[P.sqrt(1+c*X) for c in ell]
        vv=[f*prod(w for w,bit in zip(rr,ms) if bit) for f,(ms,_) in zip(vv,monom)]
        signs=product((1,-1),repeat=3)
        out=[]
        for S in signs:
            H=sum(f*prod(v for v,m in zip(S,mask) if m) for f,(mask,_) in zip(vv,monom))
            if not H:
                break
            out.append(int(H.valuation(loc)))
        if len(out)==8 and sum(out)==rv*full_norm_v:
            count=sum(j%2 for j in out)
            assert count%rv==0
            return count//rv * fo
        prec*=2
    raise RuntimeError((str(p)[:500], rv, full_norm_v, minval, out, prec, str(N)[:3600], num_conj, [(m,str(f)[:800]) for m,f in monom]))


def branch_count(z,embed,roots,prime,ell,base_factors):
    if not z:
        return 0
    monom,N,d=coefficients(z,embed,roots,prime)
    ps=places(N.numerator())|places(N.denominator())|set(base_factors)
    for mask,f in monom:
        ps.update(places(f.denominator()))
    out=sum(all_local_val(monom,N,d,p,prime,ell,base_factors) for p in [*ps,None])
    assert out%2==0
    return out


def audit(core,prime):
    v,rs,embed,roots,_=model(core,prime)
    exact_v,exact_rs,*_=model(core,None)
    ell=[P.Mod(P(str(a)),prime) for a in core]
    base_factors={P.Mod(1,prime)*x+1/a for a in ell}
    cs=Counter(); out=[]
    for m in (3,4):
        formula=four_entry if m==3 else regular5_entries
        for I in combinations(range(6),m):
            for si in (1,-1):
                if m==4:
                    pole=prod(exact_v[i] for i in I)==1
                    assert pole==(prod(v[i] for i in I)==1)
                    if pole:
                        cs['pole']+=1; continue
                z=formula(v,rs,I,si)
                exact_z=formula(exact_v,exact_rs,I,si)
                degenerate=not exact_z or exact_z in exact_v
                assert degenerate==(not z or z in v)
                if degenerate:
                    cs['degenerate']+=1; continue
                B=[branch_count(1+z*v[k],embed,roots,prime,ell,base_factors) for k in range(6) if k not in I]
                j=sum(i>0 for i in B)
                cs[j]+=1
                if j<2:
                    out.append((m,I,si,B))
    print('complete local parity in characteristic',prime,'case',core,cs,'unresolved',out,flush=True)


if __name__=='__main__':
    for core in [(F(15,14),F(-16,21),F(7,6)),(F(30464,2223),F(22815,5168),F(361,7956))]:
        audit(core,101)
