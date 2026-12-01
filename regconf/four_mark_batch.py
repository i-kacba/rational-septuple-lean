"""Eliminate and sieve the assigned four-mark curves."""

import argparse
from collections import Counter
from contextlib import chdir, contextmanager
import csv
import fcntl
from fractions import Fraction
from functools import lru_cache, partial
import io
from itertools import combinations, product
import json
from math import isqrt, lcm, prod
import multiprocessing
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import NamedTemporaryFile
from time import monotonic

import numpy as np
from cypari2 import Pari
from sympy import Poly, cancel, fraction, primerange, symbols

HERE = Path(__file__).resolve().parent
REFL = HERE.parent / "refl"
DATA = HERE / "four_mark_batch"
LEDGER = REFL / "exceptional_loci.tsv"
sys.path[:0] = [str(REFL), str(REFL / ".four-python")]

from flint import fmpq, fmpq_mpoly, fmpq_mpoly_ctx, fmpq_poly
from exceptional_four_real import equations
from four_factored_resultant import factored_resultant
from four_height import R as CANONICAL_PLANE, tag
from four_low_queue import component_exclusions
from four_piezas_plane import ABC, choices, make as make_guarded_piezas, make_chart, quadratic_spare, tuples
from mirror_models import root
from superpositions import ALL_MARKS, atom


@contextmanager
def ledger_lock():
    with (REFL/"four_low_batch"/"queue.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        yield


def read_ledger():
    raw = LEDGER.read_bytes()
    reader = csv.DictReader(io.StringIO(raw.decode()), delimiter="\t")
    return raw, reader.fieldnames, list(reader)


def write_ledger(raw, fields, records):
    if LEDGER.read_bytes() != raw:
        return False
    with NamedTemporaryFile(mode="w",dir=LEDGER.parent,prefix=".exceptional_loci.regconf.",
                            delete=False,newline="") as out:
        temporary = Path(out.name)
        writer = csv.DictWriter(out,fields,delimiter="\t")
        writer.writeheader()
        writer.writerows(records)
    try:
        temporary.chmod(LEDGER.stat().st_mode & 0o777)
        if LEDGER.read_bytes() != raw:
            return False
        os.replace(temporary,LEDGER)
        return True
    finally:
        temporary.unlink(missing_ok=True)


def eligible_rows(records):
    return [r for r in records if r["family"]=="four marks" and r["C_inc"]=="0"
            and r["local_status"]=="soluble at every place"]


def available_rows(row=None,kind=None,timeouts_only=False):
    _,_,records = read_ledger()
    protected = refl_models()
    return [r["key"] for r in eligible_rows(records)
            if r["key"] not in protected and r.get("claimed_by") in (None,"","regconf")
            and not terminal(r)
            and (not timeouts_only or timed_out(r))
            and (not row or r["key"]==row)
            and (not kind or r["key"].startswith(kind+","))]


def refl_models():
    return {key for path in REFL.glob("four_plane_None_*.json")
            for key,model in json.loads(path.read_text()).items() if model.get("factors")}


def checkpoint_json(path, data):
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(data))
    temporary.replace(path)


def claim_row(name):
    with ledger_lock():
        return claim_unlocked(name)


def claim_unlocked(name):
    for _ in range(3):
        raw,fields,records = read_ledger()
        row = next((r for r in eligible_rows(records) if r["key"]==name),None)
        if row is None or name in refl_models() or row.get("claimed_by") not in (None,"","regconf"):
            return False
        if terminal(row):
            return False
        if row.get("claimed_by")=="regconf":
            return True
        if "claimed_by" not in fields:
            fields.append("claimed_by")
        row["claimed_by"] = "regconf"
        if write_ledger(raw,fields,records):
            return True
    raise RuntimeError(f"shared ledger changed repeatedly while claiming {name}")


def board_witnesses(values, row):
    if len(values)!=7:
        return None
    pairs = list(combinations(range(7),2))
    roots = [root(1+values[i]*values[j]) for i,j in pairs]
    if any(w is None for w in roots):
        return None
    degeneracy = []
    if len(set(values))!=7:
        degeneracy.append(f"only {len(set(values))} distinct entries")
    zeros = [i+1 for i,value in enumerate(values) if not value]
    if zeros:
        degeneracy.append(f"zero entries at {zeros}")
    zero_edges = [(i+1,j+1) for (i,j),w in zip(pairs,roots) if not w]
    if zero_edges:
        degeneracy.append(f"zero radicands at {zero_edges}")
    for kind,block in equations(row):
        if kind=="P":
            (i,j),(k,l) = block
            a,b = values[i]*values[j],values[k]*values[l]
            if (a*b-1)**2!=4*(1+a)*(1+b):
                return None
            if a*b==1:
                degeneracy.append("matched product is one")
        else:
            xs = [values[i] for i in block]
            e = [1]
            for a in xs:
                e = [v+a*w for v,w in zip(e+[0],[0]+e)]
            hn = e[1]-(e[5] if len(e)==6 else 0)
            if hn*hn!=4*(1+e[2]+e[4]):
                return None
    hit = {"values":list(map(str,values)),"roots":list(map(str,roots))}
    if degeneracy:
        hit["degeneracy"] = degeneracy
    return hit


def exact(a):
    return Fraction(int(a.numerator),int(a.denominator))


def constant(poly):
    if not poly.is_constant():
        raise ValueError("polynomial still depends on a coordinate")
    return poly.leading_coefficient() if poly else fmpq(0)


def ctxq(x):
    return fmpq(x.numerator,x.denominator)


def polynomial(poly, which):
    n = len(poly.context().names())
    coeffs = {}
    for exps,c in poly.to_dict().items():
        if any(exps[i] for i in range(n) if i!=which):
            raise ValueError("polynomial still depends on another variable")
        coeffs[exps[which]] = c
    return fmpq_poly([coeffs.get(i,0) for i in range(max(coeffs,default=-1)+1)])


def rational_roots(poly):
    if not poly:
        raise ValueError("unrestricted fibre")
    return [exact(-f[0]/f[1]) for f,power in poly.factor()[1] if f.degree()==1]


def factors_without(poly, guards):
    if not poly:
        return []
    return [f for f,n in poly.factor()[1] if all(g%f for g in guards)]


def form(a,b,c,var):
    return a*var*var+b*var+c


def seventh_options(core, ext):
    for i,b in enumerate(ext):
        if 0 not in b:
            continue
        u = set(b)-{0}
        for parent in core:
            if u<set(parent):
                yield i,next(iter(set(parent)-u))


def exact_square_guards(x,d):
    board = x[1:7]
    return [d,*board,*(u-v for u,v in combinations(board,2)),
            *(d+u*v for u,v in combinations(board,2))]


@lru_cache(maxsize=1)
def piezas_chart():
    return make_chart()


def rational_abc(block, X, D, denominators):
    e = [1]
    for j in block:
        if j in (0,7):
            continue
        n,d = X[j],denominators[j]
        e = [d*a+n*b for a,b in zip(e+[0],[0]+e)]
    e += [0]*(6-len(e))
    e0,e1,e2,e3,e4,e5 = e
    c4 = D*e1*e1-4*e0*(D*D*e0+D*e2+e4)
    if 7 in block:
        return (D*e0*e0, -2*D*e0*e1-4*e0*e3, c4) if 0 in block else (D*0,D*0,c4)
    a,b = D*D*e0-e4,D*D*e1-e5
    c5 = b*b-4*D**3*e0*(D*D*e0+D*e2+e4)
    return (a*a,2*a*b-4*D**3*e0*(D*e1+e3),c5) if 0 in block else (D*0,D*0,c5)


def reduce_seventh(context,X,D,core,extra,denominators=None):
    if denominators is None:
        abc = [ABC(block,X,D) for block in extra]
        guards = exact_square_guards(X,D)
        denominators = [context.constant(1)]*len(X)
    else:
        abc = [rational_abc(block,X,D,denominators) for block in extra]
        couples = list(zip(X[1:7],denominators[1:7]))
        guards = [D,*[n for n,d in couples],*[d for n,d in couples]]
        for (a,b),(c,d) in combinations(couples,2):
            guards.extend((a*d-b*c,D*b*d+a*c))
    options = []
    for i,j in seventh_options(core,extra):
        a,b,_ = abc[i]
        n,d = -b*denominators[j]-a*X[j],a*denominators[j]
        common = n.gcd(d)
        n,d = n//common,d//common
        score = sum(n.degrees())+sum(d.degrees())
        options.append((score,i,j,n,d))
    for i,j in combinations(range(len(extra)),2):
        x,y = set(extra[i]),set(extra[j])
        shared = x&y
        if len(shared)!=4 or not {0,7}<=shared:
            continue
        a,b = sorted(shared-{0,7})
        c,d = next(iter(x-y)),next(iter(y-x))
        A,B,C,D0 = (denominators[s] for s in (a,b,c,d))
        n = D*((X[c]*D0+X[d]*C)*A*B-2*(X[a]*B+X[b]*A)*C*D0)
        q = 2*(D*A*B+2*X[a]*X[b])*C*D0
        if not q:
            continue
        common = n.gcd(q)
        n,q = n//common,q//common
        # 2+4*x_a*x_b can only vanish if the edge radicand is 1/2.
        score = sum(n.degrees())+sum(q.degrees())
        options.append((score,j,c,n,q))
    if options:
        _,idx,sibling,n,d = min(options,key=lambda o:o[:3])
        equations = [a*n*n+b*n*d+c*d*d for i,(a,b,c) in enumerate(abc) if i!=idx]
        equations.extend(n*q-m*d for _,_,_,m,q in options if (m,q)!=(n,d))
        for (a,b,c),(e,f,g) in combinations(abc,2):
            relation = (a*f-b*e)*n+(a*g-c*e)*d
            if relation:
                equations.append(relation)
        guard = guards+[n,d]
        for x,s in zip(X[1:7],denominators[1:7]):
            guard.extend((n*s-x*d,D*d*s+n*x))
        return context,X,D,abc,equations,guard,(n,d)
    # All quadratics vanish at the seventh coordinate. Two independent
    # consequences are enough for a necessary projection. Each chosen
    # pair is rechecked against all three quadratics during exact lifting.
    equations = [c for a,b,c in abc if not (a or b)]
    active = [(a,b,c) for a,b,c in abc if a or b]
    for (a,b,c),(e,f,g) in combinations(active,2):
        # Resultant in the seventh coordinate for two quadratics.
        equations.append((a*g-c*e)**2-(a*f-b*e)*(b*g-c*f))
    if len(active)==3:
        (a,b,c),(d,e,f),(g,h,i) = active
        equations.append(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
    return context,X,D,abc,equations,guards,None


def extra_mechanisms(row,parts,den=None):
    context,X,D,abc,F,guards,forced = parts
    data = list(zip(X,den or [context.constant(1)]*len(X)))
    if forced:
        data[0] = forced
    relations = list(F)
    for i in row[1:]:
        kind,*labels = ALL_MARKS[i]
        if kind=="D":
            spare,exterior = labels
            base = set(range(7))-{spare,*exterior}
            if 0 in base and not forced:
                continue
            (a,A),(b,B),(c,C) = [data[j] for j in sorted(base)]
            p,q,r = (D*A*B+a*b)*C,(D*A*C+a*c)*B,(D*B*C+b*c)*A
            relations.append((p*q+p*r+q*r)**2-4*p*q*r*(p+q+r))
        elif kind=="P":
            _,_,matching = labels
            pair = [j for edge in matching for j in edge]
            if 0 in pair and not forced:
                continue
            (a,A),(b,B),(c,C),(d,V) = (data[j] for j in pair)
            p,q = D*A*B,D*C*V
            P,Q = a*b,c*d
            relations.append((P*Q-p*q)**2-4*p*q*(P+p)*(Q+q))
    return context,X,D,abc,relations,guards,forced


@lru_cache(maxsize=1)
def piezas_forms(row):
    return extra_mechanisms(row,reduce_seventh(*piezas_chart(),*tuples(row)))


@lru_cache(maxsize=2)
def dkms_chart(core="vieta"):
    context = fmpq_mpoly_ctx.get(("e","d","z","v","u"))
    e,d,z,v,u = context.gens()
    p,q,r = u-1,v-1,z-1
    A,B,C = p*q,p*r,q*r
    D,S,T = p*q*r,A+B+C,1+p+q+r
    G = ((u-v)*z)**2-2*u*v*(u+v)*z+(u*v)**2
    if core=="reciprocal":
        total = 1+S+2*T
        scale = 2*u*v*z
        f = total-d-e
        X = [context.constant(0),d-scale,e-scale,f-scale,A,B,C]
        den = [context.constant(1),d,e,f,*([context.constant(1)]*3)]
        E = d*e*f-2*(u*v*z)**2
        return context,X,D,E,G,[D,d,e,f],den
    J = (1-d)**2
    K = 2*(1-d)*(S+d)-4*(S+D+T*d)
    N = (S+d)**2-4*(D*T+(S+D)*d)
    X = [context.constant(0),d,e,-K-e*J,A,B,C]
    denominators = [context.constant(1)]*7
    denominators[3] = J
    return context,X,D,form(J,K,N,e),G,[D,J],denominators


@lru_cache(maxsize=1)
def dkms_parts(row,core="vieta"):
    context,X,D,E,G,chart_guards,denominators = dkms_chart(core)
    _,core,_,_ = atom(ALL_MARKS[315])
    block = [tuple(sorted((*b,7))) if len(b)==4 else b for kind,b in equations(row) if kind=="R"]
    extra = sorted(set(block)-core)
    parts = reduce_seventh(context,X,D,sorted(core),extra,denominators)
    return (*extra_mechanisms(row,parts,denominators),E,G,chart_guards,denominators)


def strip_factors(poly, allowed):
    if not poly:
        return poly
    for divisor in allowed:
        while True:
            g = poly.gcd(divisor)
            if g.is_constant():
                break
            poly //= g
    return poly


def coefficient(poly,index,power):
    terms = {}
    for exps,n in poly.to_dict().items():
        if exps[index]==power:
            terms[exps[:index]+(0,)+exps[index+1:]] = n
    return poly.context().from_dict(terms)


def quadratic_remainder(poly,eq,index):
    context = eq.context()
    var = context.gens()[index]
    top = coefficient(eq,index,2)
    if not top:
        raise ValueError("fixed reduction must be quadratic")
    while poly and poly.degrees()[index]>1:
        degree = int(poly.degrees()[index])
        a = coefficient(poly,index,degree)
        poly = strip_factors(top*poly-a*var**(degree-2)*eq,[top])
    return coefficient(poly,index,1),coefficient(poly,index,0)


def two_quadratic_projections(F,eq,index,guards):
    a,b,c = (coefficient(eq,index,i) for i in (2,1,0))
    for first,second in combinations(F,2):
        x,y = quadratic_remainder(first,eq,index)
        z,w = quadratic_remainder(second,eq,index)
        if not (x or y) or not (z or w):
            continue
        if not x:
            necessary = [y,a*w*w-b*z*w+c*z*z] if z else [y,w]
        elif not z:
            necessary = [w,a*y*y-b*x*y+c*x*x]
        else:
            necessary = [x*w-z*y,a*y*y-b*x*y+c*x*x]
        if all(necessary):
            return [strip_factors(n,guards) for n in necessary]
    return []


def embedded_resultant_factors(a,b,axis):
    context = a.context()
    at = context.names().index(axis)
    if not (a and b):
        return None
    projected = factored_resultant(a,b,axis)
    if projected is None:
        return None
    return [(context.from_dict({exps[:at]+(0,)+exps[at:]:c
                                for exps,c in g.to_dict().items()}),m)
            for g,m in projected]


def resultant_polynomial(a,b,axis):
    factors = embedded_resultant_factors(a,b,axis)
    if factors is None:
        return a.context().constant(0)
    return prod((f**m for f,m in factors),start=a.context().constant(1))


def norm_factors(equation, factors, axis):
    at = equation.context().names().index(axis)
    result = []
    for f in factors:
        if f.degrees()[at]==0:
            result.append(f)
            continue
        projected = embedded_resultant_factors(equation,f,axis)
        if projected is None:
            return None
        result.extend(g for g,_ in projected)
    return result


def build_dkms(row):
    context,X,D,abc,F,guards,forced,E,G,chart_guards,denominators = dkms_parts(row)
    # Keep the factor groups of each norm through the second projection.
    # A zero resultant of any factor makes that whole norm unusable.
    e,d,z,v,u = context.gens()
    elim_guards = [d,d-1,u,v,u-1,v-1,u-v]
    norms = []
    factors,used = None,None
    candidates = sorted((f for f in F if f),key=lambda f:sum(f.degrees()))
    for chart_index,f in enumerate(candidates[:4]):
        print("DKMS source",chart_index,f.degrees(),flush=True)
        f = strip_factors(f,chart_guards)
        if not f:
            continue
        first = norm_factors(E,factors_without(f,chart_guards),"e")
        if first is None:
            continue
        first = [g for g in first if all(h%g for h in chart_guards)]
        print("DKMS first norm",chart_index,[g.degrees() for g in first],flush=True)
        norm = norm_factors(G,first,"z")
        if norm is None:
            continue
        norm = [g for g in norm if all(h%g for h in elim_guards)]
        norms.append(norm)
        if not norm:
            factors = []
            break
        for i,previous in enumerate(norms[:-1]):
            print("DKMS plane",i,len(norms)-1,flush=True)
            factors = pair_projection(previous,norm,"d")
            if factors is not None:
                used = i,len(norms)-1
                break
        if factors is not None:
            break
    return {"key":list(row),"chart":"dkms","variables":["v","u"],
            "factors":factors,"norm_factors":[list(map(str,g)) for g in norms],
            "elimination_pair":used,
            "forced":list(map(str,forced)) if forced else None}


def build_dkms_compact(row):
    core = "reciprocal"
    context,X,D,abc,F,guards,forced,E,G,chart_guards,den = dkms_parts(row,core)
    e,d,z,v,u = context.gens()
    ranked = sorted((f for f in F if f),key=lambda f:sum(f.degrees()))
    source = [strip_factors(f,chart_guards) for f in ranked[:3]]
    reduced = two_quadratic_projections(source,E,0,chart_guards)
    d_guards = [d,d-2*u*v*z,u,v,u-1,v-1,u-v]
    middle = two_quadratic_projections(reduced,G,2,d_guards)
    factors,used = direct_plane(context,middle,[f for f in d_guards if f.degrees()[2]==0],"d")
    return {"key":list(row),"chart":"dkms","variables":["v","u"],
            "factors":factors,"method":"two quadratic remainders","core":core,
            "elimination_pair":used}


@lru_cache(maxsize=1)
def dkms_ratio_parts(row):
    context = fmpq_mpoly_ctx.get(("e","d","U","r"))
    e,d,U,r = context.gens()
    B = (r+1)**2
    P,Q,Z = r*r*U-1,U-1,r*r*U-B
    A = P*Q*B
    N = P*Z
    O = Q*Z
    D = A*Z
    T = (1+P+Q)*B+Z
    C = r**4*U**3
    f = B+A+N+O+2*T-d-e
    E = d*e*f-2*C*C*B
    X = [context.constant(0),B*(d-2*C),B*(e-2*C),B*(f-2*C),A,N,O]
    den = [context.constant(1),d,e,f,*([context.constant(1)]*3)]
    _,core,_,_ = atom(ALL_MARKS[315])
    blocks = {tuple(sorted((*b,7))) if len(b)==4 else b for kind,b in equations(row) if kind=="R"}
    extra = sorted(blocks-core)
    parts = extra_mechanisms(row,reduce_seventh(context,X,D,sorted(core),extra,den),den)
    return (*parts,E,[D,B,d,e,f,d-2*C,r,r-1,U],den)


def build_dkms_ratio(row):
    context,X,D,abc,F,guards,forced,E,chart_guards,den = dkms_ratio_parts(row)
    ranked = sorted((f for f in F if f),key=lambda f:sum(f.degrees()))
    source = [strip_factors(f,chart_guards) for f in ranked[:3]]
    middle = two_quadratic_projections(source,E,0,[g for g in chart_guards if g.degrees()[0]==0])
    factors,used = direct_plane(context,middle,[g for g in chart_guards if g.degrees()[0]==0],"d")
    return {"key":list(row),"chart":"dkms-ratio","variables":["U","r"],
            "factors":factors,"elimination_pair":used}


def build_dkms_symmetric(row,directory,interpolate_pairs=None):
    from four_expensive_mixed import build, symmetric_spare_options

    _,options = symmetric_spare_options(row)
    if not options:
        return None
    name = ",".join(map(str,row))
    with chdir(REFL):
        source = build(name,directory/"symmetric",interpolate_pairs)
    return {"key":list(row),"chart":"dkms-ratio","variables":source["variables"],
            "factors":sorted(set(source["forms"].values())),"core":"symmetric",
            "projection_algorithm":"symmetric DKMS with Vieta spare"}


def pair_projection(first,second,eliminated):
    result = set()
    for a in first:
        at = a.context().names().index(eliminated)
        for b in second:
            if a.degrees()[at]==0:
                result.add(str(a))
            elif b.degrees()[at]==0:
                result.add(str(b))
            else:
                projected = factored_resultant(a,b,eliminated)
                if projected is None:
                    return None
                result.update(str(g) for g,_ in projected)
    return sorted(result)


def compact_plane(F, guards, eliminated):
    # A product of pair resultants gives a necessary projection for all
    # guarded components of the chosen two necessary equations.
    source = sorted((f for f in F if f),key=lambda f:sum(f.degrees()))
    if len(source)<2:
        return None, None
    ranks = {}
    pairs = sorted(combinations(range(len(source)),2),
                   key=lambda ij:sum(sum(source[j].degrees()) for j in ij))
    for i,j in pairs:
        for k in (i,j):
            if k not in ranks:
                ranks[k] = factors_without(source[k],guards)
            if not ranks[k]:
                return [],None
        result = pair_projection(ranks[i],ranks[j],eliminated)
        if result is not None:
            return result,(i,j)
    return None,None


def direct_plane(context, F, guards, eliminated):
    var = context.names().index(eliminated)
    if any(f.is_constant() for f in F if f):
        return [],None
    for i,j in combinations(range(len(F)),2):
        a,b = (strip_factors(F[k],guards) for k in (i,j))
        if not (a and b):
            continue
        if a.degrees()[var]==0:
            return sorted(str(f) for f,_ in a.factor()[1]),(i,j)
        elif b.degrees()[var]==0:
            return sorted(str(f) for f,_ in b.factor()[1]),(i,j)
        a,ac = strip_projection_content(a,var)
        b,bc = strip_projection_content(b,var)
        projected = factored_resultant(a,b,eliminated)
        if projected is not None:
            contents = {str(f) for q in (ac,bc) for f,_ in q.factor()[1]}
            return sorted(contents | {str(f) for f,_ in projected}),(i,j)
    return None,None


def strip_projection_content(poly,var):
    context = poly.context()
    slices = {}
    for exps,n in poly.to_dict().items():
        slices.setdefault(exps[var],{})[exps[:var]+(0,)+exps[var+1:]] = n
    content = context.constant(0)
    for terms in sorted(slices.values(),key=len):
        content = content.gcd(context.from_dict(terms))
        if content.is_constant():
            return poly,context.constant(1)
    return poly//content,content


def build_piezas_quadratic(row):
    if choices(row):
        return None
    _,X,D = piezas_chart()
    _,extra = tuples(row)
    abc = [ABC(block,X,D) for block in extra]
    try:
        _,_,_,sides = quadratic_spare(abc,X,D)
    except ArithmeticError:
        return None
    factors = pair_projection(*sides,"h")
    if factors is None:
        return None
    return {"key":list(row),"chart":"piezas","variables":["k","r"],
            "factors":factors,"method":"quadratic spare"}


def build_piezas_interpolated(row,directory):
    from four_interpolated_resultant import interpolate

    _,X,D = piezas_chart()
    try:
        choice,_,_,sides = make_guarded_piezas(row,X,D)
    except ArithmeticError:
        return None
    factors = set()
    name = ",".join(map(str,row))
    # The interpolator looks up shared factors in refl's model catalogue.
    with chdir(REFL):
        for a,b in product(*sides):
            if a.degrees()[0]==0 or b.degrees()[0]==0:
                factors.add(str(a if a.degrees()[0]==0 else b))
                continue
            folder = directory/"interpolation"/tag(str(a)+"\n"+str(b))
            folder.mkdir(parents=True,exist_ok=True)
            path = folder/"model.json"
            model = (json.loads(path.read_text()) if path.exists() else
                     interpolate(name,folder,choice,[[a],[b]]))
            factors.update(model["forms"].values())
            factors.update(model["removed_plane_guards"])
    return {"key":list(row),"chart":"piezas","variables":["k","r"],
            "factors":sorted(factors),"projection_algorithm":"exact integer interpolation"}


def build_piezas(row):
    context,X,D,abc,F,guards,forced = piezas_forms(row)
    h,k,r = context.gens()
    simple = [D,k,k-1,r,r-1,r+1,2*r-1]
    best = sorted((f for f in F if f),key=lambda f:sum(f.degrees()))
    factors,used = direct_plane(context,best[:3],simple,"h")
    if factors is None:
        factors,used = compact_plane(F,guards,"h")
    return {"key":list(row),"chart":"piezas","variables":["k","r"],
            "factors":factors,"equations":list(map(str,F)),"elimination_pair":used,
            "forced":list(map(str,forced)) if forced else None}


@lru_cache(maxsize=1)
def piezas_scale_chart():
    names = ("h","a","k","r")
    context = fmpq_mpoly_ctx.get(names)
    H,A,K,R = symbols(names)
    p = R*R-1
    q = (2*R-1)/(R-1)**2
    M = p*q
    S = ((1+M+2*q)*(A+p)+(1+M+2*p)*(K*A+q/K))/(1-M)**2
    sigma = (K+q)*(1+p*K)*(M+K*A)*(1+K*A)/(K*K*(M-1)**2)

    def convert(expr):
        return context.from_dict({powers:fmpq(int(c.p),int(c.q))
                                  for powers,c in Poly(expr,H,A,K,R).terms()})
    X,den = [],[]
    for expr in (0,S+H,S-H,A,p,K*A,q/K,0):
        n,d = fraction(cancel(expr))
        X.append(convert(n))
        den.append(convert(d))
    n,d = fraction(cancel(H*H-sigma))
    E = convert(n)
    h,a,k,r = context.gens()
    guards = [k,k-1,r,r-1,r+1,2*r-1,a,*den]
    return context,X,a,E,guards,den


@lru_cache(maxsize=1)
def piezas_scale_parts(row):
    context,X,D,E,chart_guards,den = piezas_scale_chart()
    parts = reduce_seventh(context,X,D,*tuples(row),den)
    return (*extra_mechanisms(row,parts,den),E,chart_guards,den)


def build_piezas_scale(row):
    context,X,D,abc,F,guards,forced,E,chart_guards,den = piezas_scale_parts(row)
    ff = [strip_factors(f,chart_guards) for f in
          sorted((f for f in F if f),key=lambda q:sum(q.degrees()))[:3]]
    norms = two_quadratic_projections(ff,E,0,chart_guards)
    factors,used = direct_plane(context,norms,[g for g in chart_guards if g.degrees()[0]==0],"a")
    return {"key":list(row),"chart":"piezas-scale","variables":["k","r"],
            "factors":factors,"elimination_pair":used}


def decode_piezas_scale(model,k,r):
    row = tuple(model["key"])
    context,X,D,abc,F,guards,forced,E,chart_guards,den = piezas_scale_parts(row)
    if k in (0,1) or r in (-1,0,1,Fraction(1,2)):
        return True,[]
    p,q = r*r-1,(2*r-1)/(r-1)**2
    if not root(1+p*k) or not root(1+q/k):
        return True,[]
    at = {"k":k,"r":r}
    EE = substitute(E,at)
    if not EE:
        return False,[]
    H = fmpq_poly()
    for f in F:
        g = substitute(f,at)
        if g:
            N = g if g.degrees()[0]==0 else resultant_polynomial(EE,g,"h")
            H = H.gcd(polynomial(N,1))
    if not H:
        return False,[]
    answers = []
    for A in rational_roots(H):
        if not root(A):
            continue
        loc = {**at,"a":A}
        h_poly = polynomial(substitute(E,loc),0)
        if not h_poly:
            return False,answers
        for h in rational_roots(h_poly):
            complete,hits = recover_board(row,context,X,D,abc,dict(loc,h=h),den)
            answers.extend(hits)
            if not complete:
                return False,answers
    return True,answers


@lru_cache(maxsize=256)
def powers(p,d):
    x = np.arange(p,dtype=np.int64)
    result = [np.ones(p,dtype=np.int64)]
    for _ in range(d):
        result.append(result[-1]*x%p)
    return np.array(result)


def primitive_terms(poly):
    terms = poly.to_dict()
    den = lcm(*(int(n.denominator) for n in terms.values()))
    return [(e,int(n*den)) for e,n in terms.items()]


def masks(poly, projection, p, chart):
    x,y = projection,1-projection
    deg = list(map(int,poly.degrees()))
    dx,dy = deg[x],deg[y]
    M = np.zeros((dx+1,dy+1),dtype=np.int64)
    for e,n in primitive_terms(poly):
        M[e[x],e[y]] = n%p
    X,Y = powers(p,dx),powers(p,dy)
    forms = (X.T@M)%p
    good = (forms@Y)%p==0
    if chart in ("piezas","piezas-scale","dkms","dkms-ratio"):
        square = np.zeros(p,dtype=bool)
        a = np.arange(p,dtype=np.int64)
        square[a*a%p] = True
        k,r = a[:,None],a[None,:]
        if chart.startswith("piezas"):
            edges = square[(1+(r*r-1)*k)%p]&square[(k*(k*(r-1)**2+2*r-1))%p]
        elif chart=="dkms":
            edges = square[k%p]&square[r%p]
        else:
            edges = square[k%p]
        good &= edges if projection==0 else edges.T
    finite = np.any(good,axis=1)|(forms[:,-1]==0)
    infinity = M[-1,-1]==0 or np.any((M[-1]@Y)%p==0)
    return "".join(str(int(v)) for v in finite)+str(int(infinity))


def piezas_physical_mask(poly, projection, prime, equations, scale):
    from four_physical_masks import plane_pairs, powers as projective_powers

    k, r = plane_pairs(poly, prime)
    if not len(k):
        return "0"*(prime+1)

    def values(form, square=False):
        dh, dk, dr = map(int,form.degrees())
        if square:
            dh, dk, dr = (d+d%2 for d in (dh,dk,dr))
        coefficients = np.zeros((dh+1,dk+1,dr+1),dtype=np.int64)
        entries = form.to_dict().items() if square else primitive_terms(form)
        for (i,j,l),c in entries:
            if square and c.denominator!=1:
                raise ValueError("the scale square needs integral chart coefficients")
            coefficients[i,j,l] = int(c)%prime
        kk,rr = projective_powers(prime,dk)[:,k],projective_powers(prime,dr)[:,r]
        h = (coefficients.reshape(-1,dr+1)@rr%prime).reshape(dh+1,dk+1,-1)
        return ((h*kk).sum(axis=1).T%prime)@projective_powers(prime,dh)%prime

    square = np.zeros(prime,dtype=bool)
    square[np.arange(prime)**2%prime] = True
    valid = square[values(scale,square=True)]
    for form in equations:
        valid &= values(form)==0
    allowed = np.zeros(prime+1,dtype=bool)
    allowed[(r if projection==1 else k)[np.any(valid,axis=1)]] = True
    return "".join(str(int(v)) for v in allowed)


def simple_pole(poly,projection,p):
    x,y = projection,1-projection
    degree = list(map(int,poly.degrees()))
    dx,dy = degree[x],degree[y]
    top = [0]*(dy+1)
    next_ = [0]*(dy+1)
    for exps,n in primitive_terms(poly):
        if exps[x]==dx:
            top[exps[y]] = n
        elif exps[x]==dx-1:
            next_[exps[y]] = n
    M = p*p
    def at(coeff,r,modulus):
        out = 0
        for n in reversed(coeff):
            out = (out*r+n)%modulus
        return out
    def possible(c,s,t):
        return c%p==0 and (t%p!=0 or bool(c%M)==bool(s%p))
    if possible(top[-1],next_[-1],top[-2]):
        return True
    slope = [i*top[i] for i in range(1,dy+1)]
    return any(possible(at(top,r,M),at(next_,r,p),at(slope,r,p)) for r in range(p))


def substitute(poly, known):
    return poly.subs({name:ctxq(v) for name,v in known.items()})


def specialize_plane(poly,projection,value):
    name = poly.context().names()[projection]
    return polynomial(substitute(poly,{name:value}),1-projection)


def vector_sieve_available(model,height,maxprime):
    return ((model["chart"].startswith("piezas") or model.get("core")=="symmetric") and height==1_000_000
            and maxprime>=127 and (REFL/"four_vector_sieve").exists())


def sieve_poly(poly,projection,height,model,path,maxprime):
    chart = model["chart"]
    vector = vector_sieve_available(model,height,maxprime)
    if vector and chart.startswith("piezas"):
        _,_,scale,_,eqs,_,_ = piezas_forms(tuple(model["key"]))
        equations = sorted((f for f in eqs if f),key=lambda f:sum(f.degrees()))[:3]
        plane = poly.context().from_dict(dict(primitive_terms(poly)))
        with path.open("w") as out:
            for p in primerange(3,maxprime+1):
                print(p,piezas_physical_mask(plane,projection,p,equations,scale),file=out)
    else:
        with path.open("w") as out:
            for p in primerange(3,maxprime+1):
                bits = masks(poly,projection,p,chart)
                print(p,bits,int(bits[-1]=="1" and simple_pole(poly,projection,p)),file=out)
    if vector:
        args = [str(REFL/"four_vector_sieve"),str(height),str(height),str(path)]
    else:
        binary = HERE/"four_projection_sieve"
        if not binary.exists():
            binary = HERE/"projection_sieve"
        args = [str(binary),str(height),str(height),str(path),"all"]
    with subprocess.Popen(args,stdout=subprocess.PIPE,text=True) as sieve:
        for line in sieve.stdout:
            yield Fraction(*map(int,line.split()))
        if sieve.wait():
            raise RuntimeError(f"projection sieve exited with {sieve.returncode}")


def sieve_square_poly(poly,projection,height,path,maxprime,chart):
    with path.open("w") as out:
        for p in primerange(3,maxprime+1):
            bits = masks(poly,projection,p,chart)
            print(p,"".join(bits[r*r%p] for r in range(p))+bits[p],file=out)
    H = str(isqrt(height))
    args = [str(HERE/"projection_sieve"),H,H,str(path),"nonnegative"]
    with subprocess.Popen(args,stdout=subprocess.PIPE,text=True) as sieve:
        for line in sieve.stdout:
            a,b = map(int,line.split())
            yield Fraction(a*a,b*b)
        if sieve.wait():
            raise RuntimeError(f"square-projection sieve exited with {sieve.returncode}")


def decode_piezas(row, k, r):
    context,X,D,abc,forms,guards,forced = piezas_forms(row)
    known = {"k":k,"r":r}
    if k in (0,1) or r in (-1,0,1,Fraction(1,2)):
        return True,[]
    p,q = r*r-1,(2*r-1)/(r-1)**2
    if not root(1+p*k) or not root(1+q/k):
        return True,[]
    polys = [polynomial(substitute(f,known),0) for f in forms]
    H = fmpq_poly()
    for f in polys:
        H = H.gcd(f)
    if not H:
        # The resultant can have an exceptional vertical component.
        return False,[]
    answers = []
    for h in rational_roots(H):
        at = dict(known,h=h)
        scale = root(exact(constant(substitute(D,at))))
        if not scale:
            continue
        x = [exact(constant(substitute(z,at)))/scale for z in X]
        g = fmpq_poly()
        for a,b,c in abc:
            f = fmpq_poly([constant(substitute(z,at)) for z in (c,b,a)])
            g = g.gcd(f)
        if not g:
            return False,answers
        for w in rational_roots(g):
            x[0] = w/scale
            hit = board_witnesses(x[:7],row)
            if hit:
                answers.append(hit)
    return True,answers


def recover_board(row,context,X,D,abc,at,denominators):
    scale = root(exact(constant(substitute(D,at))))
    if not scale:
        return True,[]
    ds = [exact(constant(substitute(z,at))) for z in denominators]
    if not all(ds):
        return True,[]
    x = [exact(constant(substitute(z,at)))/(scale*d) for z,d in zip(X,ds)]
    g = fmpq_poly()
    for a,b,c in abc:
        g = g.gcd(fmpq_poly([constant(substitute(z,at)) for z in (c,b,a)]))
    if not g:
        return False,[]
    answers = []
    for w in rational_roots(g):
        x[0] = w/scale
        hit = board_witnesses(x[:7],row)
        if hit:
            answers.append(hit)
    return True,answers


def decode_dkms(model,v,u):
    row = tuple(model["key"])
    variant = model.get("core","vieta")
    context,X,D,abc,F,guards,forced,E,G,chart_guards,denominators = dkms_parts(row,variant)
    if u in (0,1) or v in (0,1,u) or not root(u) or not root(v):
        return True,[]
    at = {"u":u,"v":v}
    answers = []
    g = polynomial(substitute(G,at),2)
    if not g:
        return False,[]
    zs = [z for z in rational_roots(g) if z not in (0,1) and root(z)]
    for z in zs:
        core = {**at,"z":z}
        EE = substitute(E,core)
        if not EE:
            return False,answers
        H = fmpq_poly()
        for f in F:
            q = substitute(f,core)
            if not q:
                continue
            n = q if q.degrees()[0]==0 else resultant_polynomial(EE,q,"e")
            H = H.gcd(polynomial(n,1))
            if H and H.degree()==0:
                break
        if not H:
            return False,answers
        for d in rational_roots(H):
            if d==0 or (d==1 and variant=="vieta"):
                continue
            loc = {**core,"d":d}
            e_poly = polynomial(substitute(E,loc),0)
            if not e_poly:
                return False,answers
            for e in rational_roots(e_poly):
                complete,hits = recover_board(row,context,X,D,abc,dict(loc,e=e),denominators)
                answers.extend(hits)
                if not complete:
                    return False,answers
    return True,answers


def decode_dkms_ratio(model,U,r):
    row = tuple(model["key"])
    if model.get("core")=="symmetric":
        from four_expensive_mixed import decode, UnrestrictedFibre

        try:
            traces = decode(",".join(map(str,row)),r,U)
        except UnrestrictedFibre:
            return False,[]
        hits = [board_witnesses(tuple(map(Fraction,t["entries"])),row) for t in traces]
        return True,[hit for hit in hits if hit is not None]
    context,X,D,abc,F,guards,forced,E,chart_guards,den = dkms_ratio_parts(row)
    if not root(U) or U==1 or r in (0,-1,1):
        return True,[]
    at = {"U":U,"r":r}
    E = substitute(E,at)
    if not E:
        return False,[]
    H = fmpq_poly()
    for f in F:
        g = substitute(f,at)
        if g:
            n = g if g.degrees()[0]==0 else resultant_polynomial(E,g,"e")
            H = H.gcd(polynomial(n,1))
    if not H:
        return False,[]
    answers = []
    for d in rational_roots(H):
        if not d:
            continue
        h = polynomial(substitute(E,{"d":d}),0)
        if not h:
            return False,answers
        for e in rational_roots(h):
            complete,hits = recover_board(row,context,X,D,abc,dict(at,d=d,e=e),den)
            answers.extend(hits)
            if not complete:
                return False,answers
    return True,answers


def chart_z_equals_one(poly):
    a,b = poly.context().gens()
    return not (((a-b)**2-2*a*b*(a+b)+(a*b)**2)%poly)


def rational_boundary_sieve(row,variant):
    context,X,D,abc,F,guards,forced,E,G,chart_guards,den = dkms_parts(row,variant)
    B = fmpq_mpoly_ctx.get(("e","d","t"))
    e,d,t = B.gens()

    def translate(f):
        if not f:
            return B.constant(0)
        deg_z,deg_v = map(int,f.degrees()[2:4])
        tz = [(t-2)**(2*i) for i in range(deg_z+1)]
        tv = [(t-1)**(2*i) for i in range(deg_v+1)]
        exponents = {}
        for (i,j,k,l,m),n in f.to_dict().items():
            idx = (i,j,2*(k+l+m),deg_z-k,deg_v-l)
            exponents[idx] = n
        aa = max(idx[0] for idx in exponents)
        bb = max(idx[1] for idx in exponents)
        cc = max(idx[2] for idx in exponents)
        ep = [e**i for i in range(aa+1)]
        dp = [d**i for i in range(bb+1)]
        tp = [t**i for i in range(cc+1)]
        return sum(n*ep[i]*dp[j]*tp[k]*tz[l]*tv[m] for (i,j,k,l,m),n in exponents.items())

    allowed = [t,t-1,t-2,d,*map(translate,chart_guards)]
    if variant=="vieta":
        allowed.append(d-1)
    EE = strip_factors(translate(E),allowed)
    options = []
    for f in sorted((f for f in F if f),key=lambda q:sum(q.degrees()))[:3]:
        h = strip_factors(translate(f),allowed)
        if not h:
            continue
        if h.degrees()[0]>0:
            h = resultant_polynomial(EE,h,"e")
        h = strip_factors(h,allowed)
        if h:
            options.append(h)
    if len(options)<2:
        return None
    H = fmpq_poly()
    for f,g in combinations(options,2):
        R = f if f.degrees()[1]==0 else (g if g.degrees()[1]==0 else resultant_polynomial(f,g,"d"))
        H = H.gcd(polynomial(R,2))
    if not H:
        return None
    return [(u/((t-1)**2),u) for t in rational_roots(H)
            if t not in (0,1,2) and (u:=t*t)>0]


def linear_piezas_fibres(model,plane,projection):
    row = tuple(model["key"])
    # Both Piezas charts have the same two projection coordinates. The
    # unscaled chart has only one additional coordinate after substitution.
    context,X,D,abc,F,guards,forced = piezas_forms(row)
    names = context.names()
    ordinate = names.index(model["variables"][1-projection])
    parameter = names.index(model["variables"][projection])
    a = fmpq_mpoly(str(coefficient(plane,1-projection,1)),context)
    b = -fmpq_mpoly(str(coefficient(plane,1-projection,0)),context)

    def replace(f):
        if not f:
            return f
        degree = int(f.degrees()[ordinate])
        return sum(coefficient(f,ordinate,j)*b**j*a**(degree-j) for j in range(degree+1))

    valid = [a,*[replace(g) for g in guards]]
    if any(not g for g in valid):
        return []
    active = [strip_factors(replace(f),valid) for f in
              sorted((f for f in F if f),key=lambda q:sum(q.degrees()))[:3]]
    active = sorted((f for f in active if f),key=lambda q:sum(q.degrees()))
    H = fmpq_poly()
    for f,g in combinations(active,2):
        P = f if f.degrees()[0]==0 else (g if g.degrees()[0]==0 else resultant_polynomial(f,g,names[0]))
        H = H.gcd(polynomial(P,parameter))
        if H and H.degree()==0:
            return []
    if not H:
        return None
    pairs = []
    for p in rational_roots(H):
        at = {names[parameter]:p}
        d = exact(constant(substitute(a,at)))
        if d:
            q = exact(constant(substitute(b,at)))/d
            pairs.append((p,q) if projection==0 else (q,p))
    return pairs


def quadratic_parameters(plane,projection,height):
    a,b,c = (polynomial(coefficient(plane,1-projection,i),projection) for i in (2,1,0))
    discriminant = b*b-4*a*c
    if not discriminant:
        return None
    content,mults = discriminant.factor()
    sf = fmpq_poly([content])
    special = set(rational_roots(a))
    for f,n in mults:
        if n%2:
            sf *= f
        if f.degree()==1:
            special.add(exact(-f[0]/f[1]))
    if sf.degree()==0:
        if root(exact(sf[0])) is not None:
            return None
    elif sf.degree()<=2 and height>=1_000_000:
        # A rational conic may have a dense set of parameters. Let the
        # physical incidence and scale masks filter the plane directly.
        return None
    else:
        denom = lcm(*(int(sf[i].denominator) for i in range(sf.degree()+1)))
        pari = Pari()
        pari.default("nbthreads",1)
        p = pari.Polrev([int(sf[i]*(denom*denom)) for i in range(sf.degree()+1)])
        special.update(Fraction(str(pt[0])) for pt in pari.hyperellratpoints(p,height)
                       if len(pt)==2)
    return sorted(t for t in special if max(abs(t.numerator),t.denominator)<=height)


def plane_factor_id(poly, chart):
    normalized = CANONICAL_PLANE.from_dict(poly.to_dict()) / poly.leading_coefficient()
    den = lcm(*(int(c.denominator) for c in normalized.coeffs()))
    form = str(normalized * den)
    return tag(form.replace("k", "U") if chart=="dkms-ratio" else form)


def sweep(model,maxprime,directory):
    row = tuple(model["key"])
    name = ",".join(map(str,row))
    _,_,records = read_ledger()
    excluded = component_exclusions(next(r for r in eligible_rows(records) if r["key"]==name))
    context = fmpq_mpoly_ctx.get(tuple(model["variables"]))
    reports = []
    k,r = context.gens()
    if model["chart"].startswith("piezas"):
        guards = [k,k-1,r,r-1,r+1,2*r-1,1+(r*r-1)*k,
                  (r-1)**2*k+2*r-1,(r*r-1)*(r-1)**2*k-2*r+1,
                  1+2*(r*r-1)*k,(r-1)**2*k+2*(2*r-1)]
    elif model["chart"]=="dkms":
        guards = [k,r,k-1,r-1,k-r]
    else:
        guards = [k,k-1,r,r-1,r+1,r*r*k-1,r*r*k-(1+r)**2]
        if model.get("core")=="symmetric":
            guards.extend((2*r+1,r+2))
    for i,s in enumerate(model["factors"] or []):
        checkpoint = directory/f"{i}.json"
        if checkpoint.is_file():
            reports.append(json.loads(checkpoint.read_text()))
            continue
        poly = fmpq_mpoly(s,context)
        if excluded:
            ident = plane_factor_id(poly,model["chart"])
            if ident in excluded:
                result = {"factor":i,"factor_id":ident,"excluded":excluded[ident]}
                reports.append(result)
                checkpoint_json(checkpoint,result)
                print("EXCLUDED",name,i,ident,excluded[ident],flush=True)
                continue
        if any(not (f%poly) for f in guards):
            result = {"factor":i,"guarded":True}
            reports.append(result)
            checkpoint_json(checkpoint,result)
            continue
        degree = list(map(int,poly.degrees()))
        projection = min(range(2),key=lambda j:(degree[1-j],-j))
        order = degree[1-projection]
        height = 1_000_000 if order<=8 else 100_000
        result = {"degree":degree,"projection":model["variables"][projection],
                  "height":height,"candidates":0,"points":0,"unresolved":[],
                  "septuples":[],"degenerate_hits":[]}
        if min(degree)==0:
            for value in rational_roots(polynomial(poly,projection)):
                if max(abs(value.numerator),value.denominator)>height:
                    continue
                if (model["chart"]=="dkms" or
                    (model["chart"]=="dkms-ratio" and projection==0)) and not root(value):
                    continue
                result["unresolved"].append(f"vertical plane factor at {value}")
            reports.append(result)
            checkpoint_json(checkpoint,result)
            continue
        pairs = None
        if model["chart"]=="dkms" and chart_z_equals_one(poly):
            pairs = rational_boundary_sieve(row,model.get("core","vieta"))
        elif model["chart"].startswith("piezas") and order==1:
            pairs = linear_piezas_fibres(model,poly,projection)
        if pairs is not None:
            pairs = [p for p in pairs if max(abs(p[projection].numerator),p[projection].denominator)<=height]
            result["method"] = "exact exceptional-factor elimination"
        def exact_pairs(candidates):
            for value in candidates:
                result["candidates"]+=1
                fibre = specialize_plane(poly,projection,value)
                if not fibre:
                    result["unresolved"].append(str(value))
                    continue
                for other in rational_roots(fibre):
                    yield (value,other) if projection==0 else (other,value)
        if pairs is None:
            if model["chart"]=="dkms" or (model["chart"]=="dkms-ratio" and projection==0):
                candidates = sieve_square_poly(poly,projection,height,directory/f"{i}.mask",
                                               maxprime,model["chart"])
            else:
                candidates = None
                if order==2 and (not model["chart"].startswith("piezas") or
                                 not vector_sieve_available(model,height,maxprime)):
                    candidates = quadratic_parameters(poly,projection,height)
                if candidates is None:
                    candidates = sieve_poly(poly,projection,height,model,
                                            directory/f"{i}.mask",maxprime)
                else:
                    result["method"] = "discriminant hyperelliptic sieve"
            pairs = exact_pairs(candidates)
        else:
            result["candidates"] = len(pairs)
        for args in pairs:
            result["points"]+=1
            if model["chart"]=="piezas":
                complete,hits = decode_piezas(row,*args)
            elif model["chart"]=="piezas-scale":
                complete,hits = decode_piezas_scale(model,*args)
            elif model["chart"]=="dkms-ratio":
                complete,hits = decode_dkms_ratio(model,*args)
            else:
                complete,hits = decode_dkms(model,*args)
            if not complete:
                result["unresolved"].append(list(map(str,args)))
            for hit in hits:
                if hit.get("degeneracy"):
                    hit = {"pair":list(map(str,args)),**hit}
                    print("DEGENERATE 21/21",row,hit,flush=True)
                    result["degenerate_hits"].append(hit)
                else:
                    print("SEPTUPLE",row,hit,flush=True)
                    result["septuples"].append(hit)
        reports.append(result)
        checkpoint_json(checkpoint,result)
        print("FACTOR",row,i,result["projection"],result["height"],result["points"],
              len(result["unresolved"]),flush=True)
    return reports


def batch(rows,budget,search_budget,maxprime,alternate,ratio,second_pass=False):
    counts = Counter()
    for name in rows:
        directory = DATA/name
        if (directory/"result.json").exists():
            continue
        if not claim_row(name):
            print("SKIP ownership",name,flush=True)
            continue
        print("START",name,flush=True)
        deadline = monotonic()+budget
        directory.mkdir(parents=True,exist_ok=True)
        failure = directory/"failure.json"
        interpolate = name.startswith("0,")
        if second_pass and not interpolate:
            from four_expensive_mixed import symmetric_spare_options
            _,options = symmetric_spare_options(tuple(map(int,name.split(","))))
            interpolate = bool(options)
        phases = ("model","interpolate","search") if interpolate else ("model","search")
        for phase in phases:
            is_model = phase!="search"
            artifact = directory/("model.json" if is_model else "result.json")
            if artifact.exists():
                if phase=="search" or json.loads(artifact.read_text())["factors"] is not None:
                    continue
            if phase=="search" and not json.loads((directory/"model.json").read_text())["factors"]:
                break
            args = [sys.executable,str(Path(__file__).resolve()),phase,"--row",name,
                    "--maxprime",str(maxprime)]
            if alternate:
                args.append("--alternate")
            if ratio:
                args.append("--ratio")
            if second_pass:
                args.append("--second-pass")
            with (directory/f"{phase}.log").open("a" if phase=="search" else "w") as log:
                seconds = deadline-monotonic()
                if phase=="model" and interpolate:
                    seconds = min(seconds,budget/2)
                if phase=="search" and search_budget is not None:
                    seconds = min(seconds,search_budget)
                if seconds<=0:
                    code = 124
                else:
                    child = subprocess.Popen(args,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
                    try:
                        code = child.wait(timeout=seconds)
                    except subprocess.TimeoutExpired:
                        code = 124
                    finally:
                        if child.poll() is None:
                            os.killpg(child.pid,signal.SIGTERM)
                            try:
                                child.wait(timeout=3)
                            except subprocess.TimeoutExpired:
                                os.killpg(child.pid,signal.SIGKILL)
                                child.wait()
            invalid = not artifact.is_file() or (is_model and
                       json.loads(artifact.read_text())["factors"] is None)
            if invalid:
                checkpoint_json(failure,{"phase":"model" if is_model else "search",
                                         "code":code,"seconds":max(0,round(seconds)),
                                         "pass":2 if second_pass else 1})
                if phase=="model" and interpolate:
                    print("RETRY",name,"exact integer interpolation after PRS",code,flush=True)
                    continue
                print("INCOMPLETE",name,phase,code,flush=True)
                break
        else:
            failure.unlink(missing_ok=True)
            print("COMPLETE",name,flush=True)
        status = record_row(name)
        if status:
            print("STATUS",name,status,flush=True)
            counts[status.partition("(")[0]] += 1
    return counts


def batch_row(name,budget,search_budget,maxprime,alternate,ratio,second_pass=False):
    return batch((name,),budget,search_budget,maxprime,alternate,ratio,second_pass)


def low_first(rows):
    from four_dyadic_model import systems, terms

    @lru_cache(None)
    def weight(equation):
        coefficients = terms(equation)
        return max(sum(exps) for exps,_ in coefficients),len(coefficients)

    def cost(equations):
        degrees,counts = zip(*map(weight,equations))
        return max(degrees),sum(degrees),sum(counts)

    def priority(name):
        path = DATA/name/"model.json"
        checkpoint = path.exists() and bool(json.loads(path.read_text())["factors"])
        return (not checkpoint,*min(map(cost,systems(tuple(map(int,name.split(",")))))),name)

    return sorted(rows,key=priority)


def unfinished_rows(row=None,kind=None,pending_only=False,timeouts_only=False):
    return [name for name in available_rows(row,kind,timeouts_only)
            if not (DATA/name/"result.json").exists()
            and (not pending_only or not (DATA/name/"model.log").exists())]


def live_queue(row=None,kind=None,pending_only=False,attempted=(),timeouts_only=False):
    attempted = set(attempted)
    previous = None
    order = []
    while True:
        rows = unfinished_rows(row,kind,pending_only,timeouts_only)
        if rows!=previous:
            order = low_first(name for name in rows if name not in attempted)
            previous = rows
        if not order:
            return
        name = order.pop(0)
        attempted.add(name)
        yield name


def describe(directory):
    model_path = directory/"model.json"
    result_path = directory/"result.json"
    failed_path = directory/"failure.json"
    try:
        failed_at = failed_path.stat().st_mtime_ns
        partial = json.loads(failed_path.read_text())
    except FileNotFoundError:
        partial = None
    if (partial and partial["phase"]=="model" and model_path.exists()
            and model_path.stat().st_mtime_ns>failed_at):
        partial = None
    fail = ""
    if partial:
        exit_code = partial["code"]
        if exit_code==124:
            fail = f"; {partial['phase']} reached {partial['seconds']}-second limit"
        else:
            fail = f"; {partial['phase']} exit {exit_code}"
    pass2_timeout = (partial and partial["phase"]=="model" and
                     partial["code"]==124 and partial.get("pass")==2)
    if not model_path.exists():
        if not partial and not (directory/"model.log").exists():
            return "model pending",[], "model pending"
        return "model incomplete"+fail,[], "model_timeout_pass2" if pass2_timeout else "model incomplete"
    model = json.loads(model_path.read_text())
    if model["factors"] is None:
        return ("no nonzero plane eliminant in tested chart"+fail,[],
                "model_timeout_pass2" if pass2_timeout else "elimination open")
    if not model["factors"]:
        return "necessary projection supported on recorded guard divisors",[], "guarded projection"
    if not result_path.exists():
        checkpoints = [json.loads(p.read_text()) for p in directory.glob("[0-9]*.json")]
        hits = [h for stage in checkpoints for h in stage.get("septuples",[])]
        checked = [a for a in checkpoints if "projection" in a]
        boxes = sorted({f"H({a['projection']})≤{a['height']}" for a in checked if not a["unresolved"]})
        progress = f"; completed factor bounds {', '.join(boxes)}" if boxes else ""
        return (f"{model['chart']} plane model; {len(checked)} of {len(model['factors'])} factor sweeps"
                f" checkpointed{progress}"+fail,
                hits, "search incomplete")
    result = json.loads(result_path.read_text())
    checked = [a for a in result if "projection" in a]
    open_fibres = sum(len(a["unresolved"]) for a in checked)
    hits = [h for a in checked for h in a["septuples"]]
    degenerate_hits = sum(len(a.get("degenerate_hits",[])) for a in checked)
    if not checked:
        exclusions = [a for a in result if "excluded" in a]
        if exclusions and all(a.get("guarded") or a.get("excluded") for a in result):
            proof = "; ".join(f"{a['factor_id']} {method}, {ref}"
                              for a in exclusions for method,ref in a["excluded"])
            return proof,[], "excluded all heights"
        return "necessary projection supported on recorded guard divisors",[], "guarded projection"
    info = "; ".join(sorted({f"H({a['projection']})≤{a['height']} degree {a['degree'][1-model['variables'].index(a['projection'])]}"
                           for a in checked}))
    status = "exceptional fibres open" if open_fibres else "sweep complete"
    return (f"{info}; {sum(a['points'] for a in checked)} plane pairs; "
            f"{open_fibres} unresolved fibres; {len(hits)} septuples; "
            f"{degenerate_hits} degenerate 21/21 lifts"),hits,status


def terminal(row):
    return (row.get("search_status") or "").startswith(("searched(","excluded_all_heights("))


def timed_out(row):
    status = row.get("search_status") or ""
    return status in ("model_timeout","model_timeout_pass2") or (
        "search reached " in status and "-second limit" in status)


def annotate(row):
    data,hits,status = describe(DATA/row["key"])
    if status=="sweep complete":
        factors = json.loads((DATA/row["key"]/"result.json").read_text())
        bounds = [f"H={f['height']} in {f['projection']} on factor {i}"
                  for i,f in enumerate(factors) if "projection" in f]
        row["search_status"] = "searched("+"; ".join(bounds)+")"
    elif status=="excluded all heights":
        row["search_status"] = "excluded_all_heights(disproof, "+data+")"
    elif status=="model_timeout_pass2":
        row["search_status"] = status
    elif "model reached " in data and data.endswith("-second limit"):
        row["search_status"] = "model_timeout"
    elif status=="elimination open":
        row["search_status"] = "no_eliminant"
    else:
        row["search_status"] = f"partial({data})"
    row["projection_search"] = ("regconf — computational, unformalized — "+data
                                if terminal(row) else "")
    if hits:
        marks = tuple(map(int,row["key"].split(",")))
        for hit in hits:
            values = tuple(map(Fraction,hit["values"]))
            if board_witnesses(values,marks) != hit:
                raise ValueError(f"{row['key']} checkpoint failed exact replay")
        row["point"] = "ordinary septuple: "+", ".join(hits[0]["values"])
    return hits,status


def record_row(name):
    with ledger_lock():
        return record_unlocked(name)


def record_unlocked(name):
    for _ in range(3):
        raw,fields,records = read_ledger()
        row = next((r for r in eligible_rows(records) if r["key"]==name),None)
        if row is None or row.get("claimed_by")!="regconf" or name in refl_models():
            return
        for field in ("projection_search","search_status"):
            if field not in fields:
                fields.append(field)
        hits,_ = annotate(row)
        if not terminal(row):
            row["claimed_by"] = ""
        if write_ledger(raw,fields,records):
            if hits:
                print("SEPTUPLE",name,hits,flush=True)
            return row["search_status"]
    print("LEDGER CHANGED",name,"result checkpoint retained",flush=True)


def publish(release=False):
    with ledger_lock():
        return publish_unlocked(release)


def publish_unlocked(release):
    raw,fields,records = read_ledger()
    if "claimed_by" not in fields:
        raise RuntimeError("shared ledger has lost its claims column")
    for field in ("projection_search","search_status"):
        if field not in fields:
            fields.append(field)
    totals = {}
    found = {}
    protected = refl_models()
    relevant = eligible_rows(records)
    exclusions = [r for r in records if r["family"]=="four marks" and r["C_inc"]=="0"
                  and r["D"]=="ordinary locus empty"]
    for row in exclusions:
        row["search_status"] = "excluded_all_heights(refl, FourLocalGeometry.lean; four_empty.json)"
    for row in relevant:
        if row.get("claimed_by")!="regconf" or row["key"] in protected:
            search = row.get("projection_search") or ""
            if (not terminal(row) and row.get("claimed_by")=="refl" and search.startswith("H(")
                    and "every ordinary chart branch" in search):
                row["search_status"] = "searched("+search+")"
            elif not row.get("search_status"):
                row["search_status"] = "partial(status pending)"
            if row["point"].startswith("ordinary septuple: "):
                values = tuple(map(Fraction,row["point"].removeprefix("ordinary septuple: ").split(", ")))
                witness = board_witnesses(values,tuple(map(int,row["key"].split(","))))
                if witness is None or witness.get("degeneracy"):
                    raise ValueError(f"{row['key']} ledger witness failed exact replay")
                found[row["key"]] = [witness]
        else:
            hits,_ = annotate(row)
            if release and not terminal(row):
                row["claimed_by"] = ""
            if hits:
                found[row["key"]] = hits
                print("SEPTUPLE",row["key"],hits,flush=True)
        kind = row["key"].split(",")[0]
        status = row["search_status"].partition("(")[0]
        totals.setdefault(kind,{})
        totals[kind][status] = totals[kind].get(status,0)+1
    if not write_ledger(raw,fields,records):
        return False
    labels = ("searched","model_timeout","model_timeout_pass2","no_eliminant","partial","excluded_all_heights")
    sections = ["| Nucleus | Searched | Model timeout | Second-pass model timeout | No plane eliminant | Partial or pending | Excluded at all heights |",
                "|---|---:|---:|---:|---:|---:|---:|"]
    for kind,name in (("0","Piezas"),("315","DKMS")):
        counts = totals.get(kind,{})
        sections.append("| "+name+" | "+" | ".join(str(counts.get(k,0)) for k in labels)+" |")
    if found:
        hits = [f"- `{row}` — `" + ", ".join(hit["values"]) + "`"
                for row,hits in found.items() for hit in hits]
        sections = ["**Ordinary rational septuples verified with all 21 pair squares.**",
                    "", *hits, "", *sections]
    else:
        sections = ["**No ordinary rational septuple found in the completed searches.**", "", *sections]
    reserved = sum(r["key"] in protected or r.get("claimed_by")=="refl" for r in relevant)
    claimed = sum(r.get("claimed_by")=="regconf" for r in relevant)
    sections += ["", f"The ledger has {len(relevant)} everywhere-locally-soluble rows. "
                 f"Refl has {reserved} reserved rows and regconf holds {claimed} claims. "
                 f"{len(relevant)-reserved-claimed} rows are unclaimed. "
                 f"The {len(exclusions)} certified empty loci lie outside this table."]
    report = HERE/"REPORT.md"
    text = report.read_text()
    marker = "<!-- four-mark-batch-status -->"
    end = "<!-- /four-mark-batch-status -->"
    if marker in text:
        before,after = text.split(marker,1)
        if end in after:
            after = after.split(end,1)[1]
        else:
            after = "\n\n"+after.lstrip("\n")
        report.write_text(before+marker+"\n\n"+"\n".join(sections)+"\n\n"+end+after)
    print(json.dumps(totals))
    return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("command",choices=["claim","model","interpolate","search","batch","publish"])
    ap.add_argument("--row")
    ap.add_argument("--workers",type=int,choices=(1,2,3),default=1)
    ap.add_argument("--maxprime",type=int,default=251)
    ap.add_argument("--kind",choices=["0","315"])
    ap.add_argument("--budget",type=int,default=600)
    ap.add_argument("--search-budget",type=int)
    ap.add_argument("--alternate",action="store_true")
    ap.add_argument("--ratio",action="store_true")
    ap.add_argument("--pending-only",action="store_true")
    ap.add_argument("--timeouts-only",action="store_true")
    ap.add_argument("--second-pass",action="store_true")
    ap.add_argument("--release-unsearched",action="store_true")
    args = ap.parse_args()
    if args.command=="claim":
        if not args.row:
            ap.error("claim requires --row")
        if not claim_row(args.row):
            raise SystemExit(f"cannot claim {args.row}")
        return
    if args.command=="publish":
        for _ in range(3):
            if publish(args.release_unsearched):
                return
        raise RuntimeError("shared ledger changed repeatedly during publication")
    if args.command=="batch":
        def terminate(signum,frame):
            raise SystemExit(128+signum)
        signal.signal(signal.SIGTERM,terminate)
        try:
            if args.workers==1:
                rows = live_queue(args.row,args.kind,args.pending_only,timeouts_only=args.timeouts_only)
                counts = batch(rows,args.budget,args.search_budget,args.maxprime,args.alternate,args.ratio,
                               args.second_pass)
            else:
                rows = low_first(unfinished_rows(args.row,args.kind,args.pending_only,args.timeouts_only))
                work = partial(batch_row,budget=args.budget,search_budget=args.search_budget,
                               maxprime=args.maxprime,alternate=args.alternate,ratio=args.ratio,
                               second_pass=args.second_pass)
                counts = Counter()
                with multiprocessing.get_context("fork").Pool(args.workers) as pool:
                    for result in pool.imap_unordered(work,rows,chunksize=1):
                        counts.update(result)
        finally:
            for _ in range(3):
                if publish(release=True):
                    break
        print("PASS",json.dumps(counts),flush=True)
        return
    for name in available_rows(args.row,args.kind):
        if not claim_row(name):
            print("SKIP ownership",name,flush=True)
            continue
        row = tuple(map(int,name.split(",")))
        directory = DATA/name
        directory.mkdir(parents=True,exist_ok=True)
        dest = directory/"model.json"
        model = json.loads(dest.read_text()) if dest.exists() else None
        if model is None or model["factors"] is None:
            if args.command=="interpolate":
                model = (build_piezas_interpolated(row,directory) if row[0]==0 else
                         build_dkms_symmetric(row,directory,interpolate_pairs=True))
                if model is None:
                    chart,variables = ("piezas",["k","r"]) if row[0]==0 else ("dkms-ratio",["U","r"])
                    model = {"key":list(row),"chart":chart,"variables":variables,
                             "factors":None,"projection_algorithm":"exact integer interpolation"}
            elif row[0]==0:
                builder = build_piezas_scale if args.alternate else build_piezas
                model = build_piezas_quadratic(row)
            else:
                builder = build_dkms_ratio if args.ratio else (build_dkms_compact if args.alternate else build_dkms)
                entry = next(r for r in eligible_rows(read_ledger()[2]) if r["key"]==name)
                if args.second_pass or entry["search_status"]=="model_timeout":
                    model = build_dkms_symmetric(row,directory,
                                                 interpolate_pairs=False if args.second_pass else None)
            if args.command!="interpolate" and (model is None or model["factors"] is None):
                model = builder(row)
            model.setdefault("projection_algorithm","primitive PRS")
            checkpoint_json(dest,model)
        print("MODEL",name,len(model["factors"] or []),flush=True)
        if args.command=="search" and model["factors"] is not None:
            result = directory/"result.json"
            if not result.exists():
                stats = sweep(model,args.maxprime,directory)
                checkpoint_json(result,stats)
            print("ROW",name,result.read_text(),flush=True)


if __name__=="__main__":
    main()
