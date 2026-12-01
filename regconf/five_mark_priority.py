"""Finish one shortlisted signed reflection system by exact resultant fibres."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

from five_mark_census import HERE, live_pruning
from five_mark_solve import (MIRROR, audit, count_resultant_fibres, fmpq_mpoly, fmpq_mpoly_ctx, fmpq_poly,
                            rational_points, reflected, resultant_hints, ALL_MARKS)
from five_mark_triage_followup import anchored_model, check_signed_chart
from flint import fmpq
from exceptional_reflection import G, PER


def guarded_rational(key, augmented, ctx, poles, guards):
    rational = []
    for w,u,y in rational_points(augmented,ctx):
        coords = tuple(fmpq(*q.as_integer_ratio()) for q in (w,u,y))
        if not all(g(*coords) for g in (*poles,*guards)):
            continue
        L = u*(1+2*y-y*y-u)
        rational.extend(audit(((1-L)/L,u/L-1,y*y/L-1,w/L-1),key,MIRROR))
    return rational


def field_fibre(polys, augmented, guards, modulus, certify_simple=False):
    """Use a forced linear second coordinate to reduce to a univariate ideal."""
    from cypari2 import Pari

    p = Pari()
    p.allocatemem(32<<20,768<<20,silent=True)
    p.default("nbthreads",1)
    alpha = p.varlower("fibreAlpha")
    z = p.varhigher("fibreVariable")
    minimal = p.Polrev([p(str(c)) for c in modulus],alpha)
    zero,one = p(0),p(1)

    def saturated(a, values):
        # A guard removes the full multiplicity of each common root.
        for value in values:
            if not value:
                return one
            while a.poldegree(z)>0:
                factor = p.gcd(a,value)
                if factor.poldegree(z)<=0:
                    break
                a,remainder = p.divrem(a,factor,z)
                assert not remainder
        return a

    def coefficients(f,u_powers=None):
        terms = defaultdict(dict)
        for (i,j,k),value in f.to_dict().items():
            terms[i,j][int(k)] = value
        dest = defaultdict(lambda:zero)
        for (i,j),values in terms.items():
            c = p.Mod(p.Polrev([p(str(values.get(k,0))) for k in range(max(values)+1)],alpha),minimal)
            if u_powers is None:
                assert i==0
                dest[j] = c
            else:
                dest[i] += u_powers[j]*c
        return p.Polrev([dest[i] for i in range(max(dest,default=-1)+1)],z)

    u_poly = zero
    projected = [f for f in augmented if f.degrees()[0]==0]
    for f in sorted(projected,key=lambda g:g.degrees()[1]):
        u_poly = p.gcd(u_poly,coefficients(f))
        if u_poly and u_poly.poldegree(z)==0:
            return 0,0,True
    if not u_poly:
        return None
    u_poly = saturated(u_poly,(coefficients(g) for g in guards if g.degrees()[0]==0))
    if u_poly.poldegree(z)==0:
        return 0,0,True
    if u_poly.poldegree(z)!=1:
        return None

    u = -u_poly.polcoef(0,z)/u_poly.polcoef(1,z)
    powers = [one]
    for _ in range(max(int(f.degrees()[1]) for f in (*polys,*guards))):
        powers.append(powers[-1]*u)
    w_poly = zero
    for f in polys:
        w_poly = p.gcd(w_poly,coefficients(f,powers))
        if w_poly and w_poly.poldegree(z)==0:
            return 0,0,True
    if not w_poly:
        return None
    w_poly = saturated(w_poly,(coefficients(g,powers) for g in guards))
    degree = int(w_poly.poldegree(z))
    distinct = degree-int(p.gcd(w_poly,w_poly.deriv(z)).poldegree(z))
    simple = False
    if certify_simple and degree and degree==distinct and len(polys)==3:
        (a,b,c),(d,e,f),(g,h,i) = [[coefficients(F.derivative(name),powers) for name in F.context().names()]
                                  for F in polys]
        determinant = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
        simple = p.gcd(w_poly,determinant).poldegree(z)==0
    return degree*modulus.degree(),distinct*modulus.degree(),simple


def solve_fibre(model, coeffs, multiplicity):
    names,*groups = model
    ctx = fmpq_mpoly_ctx.get(names)
    polys,augmented,poles,guards = [tuple(fmpq_mpoly(s,ctx) for s in expressions) for expressions in groups]
    factor = fmpq_poly([fmpq(c) for c in coeffs])
    q = sum(c*ctx.gens()[-1]**j for j,c in enumerate(factor))
    result = field_fibre(polys,augmented,(*poles,*guards),factor,certify_simple=multiplicity>1)
    simple = False
    if result is None:
        counts = count_resultant_fibres(ctx,augmented,q,poles,guards,None)
    else:
        degree,distinct,simple = result
        counts = degree,distinct
    if counts is None:
        raise ArithmeticError(f"Could not count the reduced fibre of degree {factor.degree()}")
    if counts[0] and multiplicity>1 and not simple:
        counts = count_resultant_fibres(ctx,augmented,q**multiplicity,poles,guards,None)
        if counts is None:
            raise ArithmeticError(f"Could not count the scheme fibre of degree {factor.degree()}")
    return tuple(map(int,counts))


def finish_fibres(ctx, polys, augmented, eliminant, poles, guards, workers):
    coeffs = eliminant.to_dict()
    p = fmpq_poly([coeffs.get((0,0,i),0) for i in range(eliminant.degrees()[-1]+1)])
    degree = distinct = 0
    factors = sorted(p.factor()[1],key=lambda t:(t[0].degree(),t[1]),reverse=True)
    model = (ctx.names(),*[tuple(map(str,group)) for group in (polys,augmented,poles,guards)])
    with ProcessPoolExecutor(max_workers=workers) as pool:
        jobs = {pool.submit(solve_fibre,model,list(map(str,factor)),multiplicity):(i,factor.degree(),multiplicity)
                for i,(factor,multiplicity) in enumerate(factors,1)}
        print("FIBRE DEGREES",[factor.degree() for factor,_ in factors],flush=True)
        for job in as_completed(jobs):
            counts = job.result()
            print("FIBRE COUNTS",jobs[job],*counts,flush=True)
            degree += counts[0]
            distinct += counts[1]
    return int(2*degree),int(2*distinct)


def equivalent_permutation(key,other):
    def forms(ids):
        return {str(f/f.leading_coefficient()) for i in ids if (f:=reflected(ALL_MARKS[i][1]))}

    target = forms(other[1:])
    for permutation,action in zip(G,PER):
        if forms(action[i] for i in key[1:])==target:
            return permutation
    raise ValueError(f"No reflection-preserving equivalence between {key} and {other}")


def relabel_rational(rational, other, permutation):
    lifts = {}
    for hit in rational:
        values = [None]*7
        for i,j in enumerate(permutation):
            values[j] = Fraction(hit["values"][i])
        t = values[0]
        for new in audit((t*t,t*values[1],t*values[3],t*values[5]),other,MIRROR):
            lifts[tuple(new["values"])] = new
    return list(lifts.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("key")
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--equivalent",action="append",default=[])
    parser.add_argument("--workers",type=int,choices=range(1,6),default=4)
    args = parser.parse_args()
    key = tuple(map(int,args.key.split(",")))
    coupled = [key,*[tuple(map(int,s.split(","))) for s in args.equivalent]]
    census = {tuple(r["key"]):r for r in json.loads((HERE/"five_mark_census.json").read_text())}
    if key in live_pruning():
        print("PRUNED",key,flush=True)
        return
    check_signed_chart()
    relabelings = {other:equivalent_permutation(key,other) for other in coupled if other!=key}
    ctx,polys,poles,guards = anchored_model(key)
    augmented,eliminant = resultant_hints(ctx,polys,poles,guards)
    rational = guarded_rational(key,augmented,ctx,poles,guards)
    print("ELIMINANT DEGREE",eliminant.degrees()[-1],"RATIONAL POINTS",len(rational),flush=True)
    with args.output.open("a") as out:
        def save(key,**values):
            out.write(json.dumps({**census[key],"chart":"signed-mirror-560",**values})+"\n")
            out.flush()
        save(key,status="partial",rational=rational,eliminant_degree=int(eliminant.degrees()[-1]))
        for hit in rational:
            if hit["septuple"]:
                print("SEPTUPLE",hit,flush=True)
                subprocess.run([sys.executable,str(HERE.parent/"lean"/"make_submission.py"),
                                *hit["values"],"--out",str(HERE/"FiveMarkSubmission.lean")],check=True)
                return
        degree,distinct = finish_fibres(ctx,polys,augmented,eliminant,poles,guards,args.workers)
        for other in coupled:
            if other in live_pruning():
                continue
            lifts = rational if other==key else relabel_rational(rational,other,relabelings[other])
            save(other,status="complete",dimension=0 if degree else -1,degree=degree,
                 distinct=distinct,rational=lifts,eliminant_degree=int(eliminant.degrees()[-1]))
        print("COMPLETE",key,degree,distinct,flush=True)


if __name__=="__main__":
    main()
