"""Symmetric model of 560,561,600,601,602 and its rational fibres."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm
import json
import subprocess
import sys

from five_mark_surface_fibres import fmpq
from five_mark_surfaces import HERE, blocks
from flint import fmpq_mpoly, fmpq_mpoly_ctx, fmpq_poly
from superpositions_weak import regular, square


KEY = (560,561,600,601,602)
R = fmpq_mpoly_ctx.get(('u','v','c'))
u,v,c = R.gens()
T1,T2,T3 = u+c,v+u*c,v*c
s,p = 2*(T1+2*T3),T1*T1-4*(1+T2)
E1,E2,E3,E4 = u+s,v+u*s+p,v*s+u*p,v*p
A, L, C = (1-E4)**2,-2*((1+E4)*E1+2*E3),E1**2-4*(1+E2+E4)
F = (T1*A-L-T3*C)**2-4*A*((1+T2)*(A+C)-(T1+T3)*L)


def at(f, values):
    return f.subs({k:fmpq(*Fraction(v).as_integer_ratio()) for k,v in values.items()})


def lifts(u0,v0,c0):
    def roots(s0,p0):
        delta = s0*s0-4*p0
        if delta>0 and square(delta):
            d = Fraction(isqrt(delta.numerator),isqrt(delta.denominator))
            return (s0+d)/2,(s0-d)/2
    val = tuple(fmpq(*x.as_integer_ratio()) for x in (u0,v0,c0))
    if not A(*val):
        return
    ab = roots(u0,v0)
    de = roots(Fraction(str(s(*val))),Fraction(str(p(*val))))
    fg = roots(Fraction(str(-L(*val)/A(*val))),Fraction(str(C(*val)/A(*val))))
    if ab is None or de is None or fg is None:
        return
    xs = (*ab,c0,*de,*fg)
    assert all(regular([xs[i] for i in b])==0 for b in blocks(KEY))
    return xs


def point_audit(xs):
    failed = sum(not square(1+a*b) for a,b in combinations(xs,2))
    if any(not a for a in xs):
        return "zero entry",failed
    if len(set(xs))!=7:
        return "collision",failed
    if any(1+a*b==0 for a,b in combinations(xs,2)):
        return "zero radicand",failed
    return "nonsquare" if failed else "septuple",failed


def cover_certificate():
    # w^2 = (1+ac)(1+bc) = 1+uc+vc^2. The elimination substitutes
    # u=(w^2-1-vc^2)/c and clears c^10. In the output, u names w.
    wnum = u*u-1-v*c*c
    norm = sum(a*wnum**i*v**j*c**(10-i+k) for (i,j,k),a in F.to_dict().items())
    gamma = norm.factor()[1]
    assert len(gamma)==2 and all(m==1 and g.degrees()[2]>0 for g,m in gamma)
    g,h = [g for g,_ in gamma]
    flipped = g.compose(-u,v,c)
    assert flipped/flipped.leading_coefficient()==h/h.leading_coefficient()

    # After adjoining sqrt(1+v), the residual quadratic covers have
    # discriminants u^2-4v and 1+(u-c)^2-4(1+v), up to squares.
    tests = (
        (u,u*u/4,p+1),
        (u+c,(u*u-3)/4,u*u-4*v),
    )
    out = dict(sqrt_J_factors=[str(g),str(h)],branches=[])
    for U,V,other in tests:
        restriction = F.compose(U,V,c)
        simple = sum(g.degrees()[2] for g,m in restriction.factor()[1] if m==1 and g.degrees()[2]>0)
        simple_pieces = [g for g,m in restriction.factor()[1] if m==1 and g.degrees()[2]>0]
        assert all(g.gcd(other.compose(U,V,c)).is_constant() for g in simple_pieces)
        # A simple root in c gives a transverse intersection with the
        # discriminant divisor in the plane where the base parameter is fixed.
        assert all(not (F.derivative('c').compose(U,V,c)%g==0 and
                        F.derivative('u').compose(U,V,c)%g==0) for g in simple_pieces)
        out['branches'].append(dict(simple=int(2*simple),restriction=str(restriction),
                                    factors=[str(g) for g in simple_pieces]))
    out['generic_genus_lower'] = 1+4*(3-1)+sum(r['simple'] for r in out['branches'])
    assert out['generic_genus_lower']==29
    return out


def heights(H,positive=False):
    return sorted({Fraction(a,b) for b in range(1,H+1) for a in range(1 if positive else -H,H+1)
                   if gcd(a,b)==1})


def search(factors,Hv,Hu):
    rows = dict(fibres=0,base_points=0,lifts=[])
    sums = heights(Hu,positive=True)+[Fraction(0)]
    for v0 in heights(Hv):
        if not v0 or v0==-1 or not square(1+v0):
            continue
        fs = [at(f,dict(v=v0)) for f in factors]
        rows['fibres']+=1
        for u0 in sums:
            if u0*u0-4*v0<=0 or not square(u0*u0-4*v0):
                continue
            cos = [at(f,dict(u=u0)) for f in fs]
            for co in cos:
                coeff = {k[2]:a for k,a in co.to_dict().items()}
                if not coeff:
                    rows.setdefault('free_fibres',[]).append(list(map(str,(u0,v0))))
                    continue
                pol = fmpq_poly([coeff.get(i,0) for i in range(max(coeff)+1)])
                for factor,_ in pol.factor()[1]:
                    if factor.degree()!=1:
                        continue
                    c0 = Fraction(str(-factor[0]/factor[1]))
                    rows['base_points']+=1
                    if xs := lifts(u0,v0,c0):
                        reason,bad = point_audit(xs)
                        rows['lifts'].append(dict(values=list(map(str,xs)),outcome=reason,nonsquares=bad))
                        if reason=='septuple':
                            subprocess.run([sys.executable,'../lean/make_submission.py',*map(str,xs),
                                            '--out','FiveMarkSurfaceSubmission.lean'],check=True)
                            raise SystemExit('SEPTUPLE '+str(rows['lifts'][-1]))
    return rows


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--search',type=int,nargs=2,default=(150,250))
    ap.add_argument('--genus',action='store_true')
    ap.add_argument('--cover',action='store_true')
    args = ap.parse_args()
    if args.cover:
        result = cover_certificate()
        (HERE/'five_mark_surface_symmetric_cover.json').write_text(json.dumps(result,indent=1)+'\n')
        print([r['simple'] for r in result['branches']],result['generic_genus_lower'],flush=True)
        return
    if args.genus:
        from four_branch import absolute
        from four_genus import get_genus

        model = json.loads((HERE/'five_mark_surface_symmetric.json').read_text())
        out = []
        plane = fmpq_mpoly_ctx.get(('k','r'))
        path = HERE/'five_mark_surface_symmetric_genus.json'
        for sample in model['slices']:
            axis = R.names().index(sample['axis'])
            for record in sample['factors']:
                f = fmpq_mpoly(record['polynomial'],R)
                denom = lcm(*(int(a.denominator) for a in f.coeffs()))
                g = plane.from_dict({ij[:axis]+ij[axis+1:]:a*denom for ij,a in f.to_dict().items()})
                res = get_genus(str(g))
                if not res['abs_certificate']:
                    res['abs_certificate'] = absolute(str(g))
                row = dict(axis=sample['axis'],value=sample['value'],**res)
                out.append(row)
                path.write_text(json.dumps(out,indent=1)+'\n')
                print({k:v for k,v in row.items() if k!='fibres'},flush=True)
        return
    _, fac = F.factor()
    model = {"key":KEY,"polynomial":str(F),"factors":[],"slices":[]}
    for f,m in fac:
        rec = dict(polynomial=str(f),degrees=list(map(int,f.degrees())),multiplicity=int(m))
        model['factors'].append(rec)
        print({k:v for k,v in rec.items() if k!='polynomial'},flush=True)
        for axis,value in (('v',3),('v',8),('u',2),('c',2),('c',3)):
            g = at(f,{axis:value})
            sliced = dict(axis=axis,value=value,degrees=list(map(int,g.degrees())),factors=[])
            if g:
                for h,n in g.factor()[1]:
                    sliced['factors'].append(dict(polynomial=str(h),degrees=list(map(int,h.degrees())),multiplicity=int(n)))
            model['slices'].append(sliced)
    (HERE/'five_mark_surface_symmetric.json').write_text(json.dumps(model,indent=1)+'\n')
    model['search'] = search([f for f,_ in fac],*args.search)
    (HERE/'five_mark_surface_symmetric.json').write_text(json.dumps(model,indent=1)+'\n')
    print(model['search'],flush=True)


if __name__=='__main__':
    main()
