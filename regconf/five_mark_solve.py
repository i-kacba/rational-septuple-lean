"""Exact dimension, scheme length and rational fibres for five-mark systems."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, groupby
import json
from math import prod
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
from time import monotonic

from five_mark_census import HERE, REFL, live_pruning
from five_mark_triage import read_triage
sys.path.insert(0,str(REFL/".four-python"))
from flint import fmpq_mpoly, fmpq_mpoly_ctx, fmpq_poly
from superpositions import ALL_MARKS, atom
from superpositions_weak import pieces, regular
from exceptional_four_real import equations
from four_height import root

CAS = REFL/".four-cas"/"usr"
PHYSICAL = fmpq_mpoly_ctx.get(tuple(f"x{i}" for i in range(7)))
MIRROR = fmpq_mpoly_ctx.get(("t","a","b","c"))
PIEZAS = fmpq_mpoly_ctx.get(("w","h","a","k","r"))
PIEZAS_REDUCED = fmpq_mpoly_ctx.get(("h","a","k","r"))
PIEZAS_RATIONAL = fmpq_mpoly_ctx.get(("w","h","k","r"))
PIEZAS_RATIONAL_REDUCED = fmpq_mpoly_ctx.get(("h","k","r"))
DKMS = fmpq_mpoly_ctx.get(("w","e","d","U","r"))
DKMS_REDUCED = fmpq_mpoly_ctx.get(("e","d","U","r"))
REDUCED = {PIEZAS:PIEZAS_REDUCED,PIEZAS_RATIONAL:PIEZAS_RATIONAL_REDUCED,DKMS:DKMS_REDUCED}


def fraction(x):
    return Fraction(int(x.numerator),int(x.denominator))


def localize(poly, divisors):
    for divisor in divisors:
        while poly:
            g = poly.gcd(divisor)
            if g.is_constant():
                break
            poly //= g
    return poly


@lru_cache(None)
def mirror_coordinates():
    t,a,b,c = MIRROR.gens()
    x = (t,a,t-a,b,t-b,c,t-c)
    one = MIRROR.constant(1)
    den = (one,one,1+a,one,1+b,one,1+c)
    return t,x,den


@lru_cache(None)
def reflected(block):
    t,x,den = mirror_coordinates()
    # Homogeneous elementary symmetric sums after taking a common denominator.
    e = [MIRROR.constant(1)]
    for j in block:
        e = [den[j]*u + x[j]*v for u,v in zip(e+[0],[0]+e)]
    e0,e1,e2,e3,e4,*tail = e
    if tail:
        f = (t*t*e1-tail[0])**2-4*t**3*e0*(t*t*e0+t*e2+e4)
    else:
        f = t*e1**2-4*e0*(t*t*e0+t*e2+e4)
    # These factors are all units on the ordinary reconstruction chart.
    return localize(f,mirror_guards()[0]+mirror_guards()[1])


@lru_cache(None)
def mirror_guards():
    t,n,d = mirror_coordinates()
    poles = (t,*(f for f in d if not f.is_constant()))
    guards = (*n,*(n[i]*d[j]-n[j]*d[i] for i,j in combinations(range(7),2)),
              *(t*d[i]*d[j]+n[i]*n[j] for i,j in combinations(range(7),2)))
    return poles, tuple({str(f):f for f in guards if not f.is_constant()}.values())


@lru_cache(None)
def mirror_fourth_sum(shared,u,v):
    t,n,d = mirror_coordinates()
    den = t.context().constant(1)
    num = t.context().constant(0)
    prn,prd = den,den
    for i,coef in (*((j,-2) for j in shared),(u,1),(v,1)):
        num = d[i]*num+coef*n[i]*den
        den *= d[i]
    for i in shared:
        prn *= n[i]
        prd *= d[i]
    return localize(t*num*prd-4*prn*den,mirror_guards()[0]+mirror_guards()[1])


def mirror_system(eq):
    previous = {}
    polynomials = []
    for _,block in eq:
        if len(block)==4:
            for shared in combinations(block,3):
                if shared in previous:
                    u, = set(block)-set(shared)
                    polynomials.append(mirror_fourth_sum(shared,u,previous[shared]))
                    break
            else:
                polynomials.append(reflected(block))
            for shared in combinations(block,3):
                previous.setdefault(shared,next(i for i in block if i not in shared))
        else:
            polynomials.append(reflected(block))
    return polynomials


@lru_cache(None)
def piezas_coordinates(ctx=PIEZAS):
    if ctx==PIEZAS_RATIONAL:
        from four_piezas_plane import make_chart

        _,entries,scale = make_chart()
        w,h,k,r = ctx.gens()
        den = [scale.context().constant(1)]*7
        quad = None
        guards = [k,k-1,r,r-1,r+1,2*r-1]
    else:
        from four_mark_batch import piezas_scale_chart

        _,entries,scale,quad,guards,den = piezas_scale_chart()
        w,*_ = ctx.gens()
        guards = [ctx.from_dict({(0,*ex):v for ex,v in f.to_dict().items()}) for f in guards]

    def lift(f):
        return ctx.from_dict({(0,*ex):value for ex,value in f.to_dict().items()})
    return lift(scale),[w,*map(lift,entries[1:7])],list(map(lift,den[:7])),lift(quad) if quad is not None else None,tuple(guards)


def normalized_regular(block,a,n,d):
    e = [a.context().constant(1)]
    for i in block:
        e = [d[i]*u+n[i]*v for u,v in zip(e+[0],[0]+e)]
    e0,e1,e2,e3,e4,*tail = e
    if tail:
        return (a*a*e1-tail[0])**2-4*a**3*e0*(a*a*e0+a*e2+e4)
    return a*e1*e1-4*e0*(a*a*e0+a*e2+e4)


@lru_cache(None)
def scale_regular(block,ctx):
    a,n,d,_,_ = piezas_coordinates(ctx)
    return normalized_regular(block,a,n,d)


@lru_cache(None)
def dkms_coordinates():
    from four_mark_batch import coefficient

    w,e,d,U,r = DKMS.gens()
    B = (r+1)**2
    P,Q,Z = r*r*U-1,U-1,r*r*U-B
    scale = P*Q*Z*B
    n = [w,d,e,DKMS.constant(0),P*Q*B,P*Z,Q*Z]
    den = [DKMS.constant(1)]*7
    seed = localize(normalized_regular((1,2,4,5,6),scale,n,den),(scale,))
    A,K = (coefficient(seed,1,i) for i in (2,1))
    assert A
    common = A.gcd(K)
    if common:
        A,K = A//common,K//common
    n[3],den[3] = -K-A*e,A
    return scale,n,den,(scale,U,r,r+1,A)


def guarded_board_equations(scale,n,d,zeros):
    return (*n,*(n[i]*d[j]-n[j]*d[i] for i,j in combinations(range(7),2)),
              *(scale*d[i]*d[j]+n[i]*n[j] for i,j in combinations(range(7),2) if (i,j) not in zeros))


def normalized_piezas(block,scale,n,d):
    (i,j),(k,l) = block
    a,b = n[i]*n[j],n[k]*n[l]
    c,f = scale*d[i]*d[j],scale*d[k]*d[l]
    return (a*b-c*f)**2-4*(a+c)*(b+f)*c*f


def reduce_spare(ctx, eq, zeros, scale, n, d, polynomials, poles, guards):
    from four_mark_batch import coefficient

    if zero := next((edge for edge in zeros if 0 in edge),None):
        _,j = zero
        numerator,denominator = -scale*d[j],n[j]
    else:
        blocks = {block for kind,block in eq if kind=="R"}
        siblings = [(block,other) for block in sorted(blocks) if 0 in block
                    for other in sorted(blocks) if 0 not in other and len(block)==len(other)
                    and set(block[1:]) < set(other)]
        if not siblings:
            return ctx,[localize(f,poles+guards) for f in polynomials if f],poles,guards,None
        block,other = min(siblings,key=lambda pair:(len(pair[0]),pair))
        j, = set(other)-set(block)
        f = normalized_regular(block,scale,n,d)
        leading,linear = (coefficient(f,0,i) for i in (2,1))
        numerator,denominator = -linear*d[j]-leading*n[j],leading*d[j]
    common = numerator.gcd(denominator)
    nonzero = denominator
    numerator,denominator = numerator//common,denominator//common
    small = REDUCED[ctx]

    def project(f):
        return small.from_dict({ex[1:]:coef for ex,coef in f.to_dict().items()})

    u,v = project(numerator),project(denominator)

    def drop(f):
        if not f:
            return small.constant(0)
        degree = f.degrees()[0]
        return sum(project(coefficient(f,0,i))*u**i*v**(degree-i) for i in range(degree+1))

    poles = tuple(map(drop,(*poles,nonzero)))
    guards = tuple(f for f in map(drop,guards) if not f.is_constant())
    polys = (drop(f) for f in polynomials)
    return small,[localize(f,poles+guards) for f in polys if f],poles,guards,(u,v)


def dkms_system(eq,zeros):
    scale,n,d,poles = dkms_coordinates()
    polynomials = [normalized_regular(block,scale,n,d) if kind=="R" else normalized_piezas(block,scale,n,d)
                   for kind,block in eq]
    polynomials.extend(scale*d[i]*d[j]+n[i]*n[j] for i,j in zeros)
    guards = tuple({str(f):f for f in guarded_board_equations(scale,n,d,zeros) if not f.is_constant()}.values())
    return reduce_spare(DKMS,eq,zeros,scale,n,d,polynomials,poles,guards)


def piezas_system(key,eq,zeros,ctx):
    scale,n,d,quad,poles = piezas_coordinates(ctx)
    primary = ALL_MARKS[key[0]]
    base_fifths = atom(primary)[1]
    polynomials = [quad] if quad is not None else []
    for kind,block in eq:
        if kind=="R" and block not in base_fifths:
            polynomials.append(scale_regular(block,ctx))
        if kind=="P" and block!=primary[3]:
            polynomials.append(normalized_piezas(block,scale,n,d))
    polynomials.extend(scale*d[i]*d[j]+n[i]*n[j] for i,j in zeros)
    guards = tuple(f for f in guarded_board_equations(scale,n,d,zeros) if not f.is_constant())
    return reduce_spare(ctx,eq,zeros,scale,n,d,polynomials,(scale,*poles),guards)


@lru_cache(maxsize=32)
def system(key,piezas_chart="scale"):
    marked = tuple(ALL_MARKS[i] for i in key)
    eq = equations(key)
    if marked[0][0]=="F":
        assert marked[0]==("F",0,((1,2),(3,4),(5,6)))
        return MIRROR,mirror_system(eq),*mirror_guards(),None
    x = PHYSICAL.gens()
    zeros = {m[1] for m in marked if m[0]=="Z"}
    if marked[0][0]=="P":
        return piezas_system(key,eq,zeros,PIEZAS if piezas_chart=="scale" else PIEZAS_RATIONAL)
    if marked[0][0]=="D":
        return dkms_system(eq,zeros)
    polynomials = [regular([x[i] for i in block]) if kind=="R" else pieces(x,block)
                   for kind,block in eq]
    polynomials.extend(1+x[i]*x[j] for i,j in zeros)
    guards = [*x,*(a-b for a,b in combinations(x,2)),
              *(1+x[i]*x[j] for i,j in combinations(range(7),2) if (i,j) not in zeros)]
    return PHYSICAL,polynomials,(),guards,None


def singular(code,budget):
    env = {**os.environ,"LD_LIBRARY_PATH":str(CAS/"lib"),
           "SINGULARPATH":str(CAS/"share/singular/LIB")}

    def limit_memory():
        cap = 2 << 30
        resource.setrlimit(resource.RLIMIT_AS,(cap,cap))

    # Darwin rejects this address-space limit even when its reported hard limit is unlimited.
    preexec = limit_memory if sys.platform=="linux" else None
    try:
        run = subprocess.run([str(CAS/"bin/Singular"),"-q","-t","--no-rc",
                              "--cpus=1","--threads=1","--flint-threads=1"],input=code,
                             text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                             env=env,timeout=budget,preexec_fn=preexec,check=False)
    except subprocess.TimeoutExpired as e:
        return "timeout",(e.stdout or b"").decode(errors="replace")
    return ("complete" if run.returncode==0 and "@done" in run.stdout
            and not any(l.lstrip().startswith("?") for l in run.stdout.splitlines()) else "error"),run.stdout


def resultant_hints(ctx,polys,poles,guards):
    from four_factored_resultant import factored_resultant

    h,k,r = ctx.names()
    plane = fmpq_mpoly_ctx.get((k,r))

    def resultant(a,b,axis,target,padding):
        factors = factored_resultant(a,b,axis)
        if factors is None:
            return target.constant(0)
        output = []
        for f,m in factors:
            lifted = ctx.from_dict({(0,)*padding+ex:v for ex,v in f.to_dict().items()})
            if all(g%lifted for g in (*poles,*guards)):
                output.append((lifted if target==ctx else target.from_dict(f.to_dict()))**m)
        return prod(output,start=target.constant(1))

    first = sorted(polys,key=lambda f:len(f.to_dict()))[:3]
    planes = [plane.from_dict({ex[1:]:v for ex,v in f.to_dict().items()})
              for f in first if not f.degrees()[0]]
    planes += [f for a,b in combinations(first,2) if a.degrees()[0] and b.degrees()[0]
               if (f:=resultant(a,b,h,plane,1))]
    eliminant = ctx.constant(0)
    planes.sort(key=lambda f:(f.degrees()[0],sum(f.degrees()),len(f.to_dict())))
    constraints = 0
    for a,b in combinations(planes,2):
        if a.degrees()[0] or b.degrees()[0]:
            if f:=resultant(a,b,k,ctx,2):
                eliminant = eliminant.gcd(f)
                constraints += 1
                if eliminant.is_constant() or constraints==2:
                    break
    lifted = [ctx.from_dict({(0,*ex):v for ex,v in f.to_dict().items()}) for f in planes]
    return [*polys,*lifted,*([eliminant] if eliminant else [])],eliminant


def count_resultant_fibres(ctx,polys,eliminant,poles,guards,budget):
    if not eliminant:
        return None
    projected = fmpq_poly([eliminant.to_dict().get((0,0,i),0)
                           for i in range(eliminant.degrees()[-1]+1)])
    factors = projected.factor()[1]
    if not factors:
        return 0,0
    h,k,r = ctx.names()
    code = ['LIB "primdec.lib";']
    for i,(factor,multiplicity) in enumerate(factors):
        # A separable root alpha of p has p(alpha+s) equal to s times a unit.
        # Working modulo s^m retains its scheme multiplicity exactly.
        root_name = "alpha"
        coeff = f"(0,{root_name})"
        modulus = f"minpoly={str(factor).replace('x',root_name)};"
        if factor.degree()==1:
            root_name = f"({-factor[0]/factor[1]})"
            coeff,modulus = "0",""
        thickening = multiplicity>1
        root_expr = f"({root_name}+delta)" if thickening else root_name
        def substitute(f):
            return re.sub(rf"\b{re.escape(r)}\b",root_expr,str(f))

        code.extend([f"ring F{i}={coeff},({h},{k}{',delta' if thickening else ''}),dp;",modulus,"option(redSB);"])
        relations = []
        if not thickening:
            code.append("poly kEliminant=0;")
        for p in polys:
            if not thickening and not p.degrees()[0]:
                code.append(f"kEliminant=gcd(kEliminant,{substitute(p)});")
            else:
                relations.append(substitute(p))
        if thickening:
            relations.append(f"delta^{multiplicity}")
        else:
            relations.append("kEliminant")
        code.append(f"ideal G=slimgb(ideal({','.join(relations)}));")
        code.extend(f"if(dim(G)>=0){{ G=sat(G,ideal({substitute(p)})); }}" for p in (*poles,*guards))
        code.append(f"""
if(dim(G)<0){{ print("@fibre {i} 0 0"); }}
if(dim(G)==0){{
  ideal J=std(radical(G));
  print("@fibre {i} "+string(vdim(G))+" "+string(vdim(J)));
}}
""")
    code.extend(['print("@done");','quit;'])
    status,out = singular("\n".join(code),budget)
    if status!="complete":
        return None
    counts = [tuple(map(int,l.split()[1:])) for l in out.splitlines() if l.startswith("@fibre ")]
    if len(counts)!=len(factors):
        return None
    return tuple(sum(factors[i][0].degree()*lengths[j] for i,*lengths in counts) for j in (0,1))


def commands(ctx,polys,poles,guards,basis_method="std"):
    name = ",".join(ctx.names())
    relations = ",".join(str(f) for f in polys)
    pole_steps = "\n".join(f"G=sat(G,ideal({p}));" for p in poles)
    guard_steps = "\n".join(f"G=sat(G,ideal({g}));" for g in guards)
    if basis_method=="homogeneous-modular":
        basis = f'''LIB "modstd.lib";
ring HR=0,({name},homvar),dp;
ideal J={relations};
ideal HB=modStd(homog(J,homvar),1);
setring R;
map dehom=HR,{name},1;
ideal G=std(dehom(HB));'''
    elif basis_method=="mirror-pole-std" and ctx==MIRROR:
        basis = f'''LIB "customstd.lib";
map toPoleCoordinates=R,t,a-1,b-1,c-1;
map fromPoleCoordinates=R,t,a+1,b+1,c+1;
ideal I={relations};
ideal J=satstd(toPoleCoordinates(I),ideal(t,a,b,c));
ideal G=std(fromPoleCoordinates(J));'''
    else:
        method = {"mirror-pole-std":"std","piezas-prs":"slimgb"}.get(basis_method,basis_method)
        basis = f"ideal G={method}(ideal({relations}));"
    raw = '' if basis_method=="mirror-pole-std" and ctx==MIRROR else 'print("@raw "+string(dim(G)));'
    return f'''
LIB "primdec.lib";
ring R=0,({name}),dp;
option(redSB);
short=0;
{basis}
{raw}
{pole_steps}
print("@chart "+string(dim(G)));
if({1 if ctx in (*REDUCED,*REDUCED.values()) else 0} || dim(G)>0){{
{guard_steps}
}}
int D=dim(G);
print("@dimension "+string(D));
if(D<=0){{
  int lengthQ=vdim(G);
  print("@degree "+string(lengthQ));
  if(D==0){{
    ring L=0,({name}),lp;
    short=0;
    ideal B=fglm(R,G);
    intvec lastWeights={','.join('0' for _ in ctx.names()[:-1])},1;
    intvec otherWeights={','.join('1' for _ in ctx.names()[:-1])},0;
    int ii;
    poly shape;
    for(ii=1;ii<=size(B);ii++){{
      print("@basis "+string(B[ii]));
      if(deg(B[ii],lastWeights)==lengthQ && deg(B[ii],otherWeights)==0){{ shape=B[ii]; }}
    }}
    print("@lex_done");
    if(shape!=0){{
      print("@distinct "+string(lengthQ-deg(gcd(shape,diff(shape,var(nvars(L)))))));
    }} else {{
      setring R;
      ideal J=std(radical(G));
      print("@distinct "+string(vdim(J)));
    }}
  }}
}}
print("@done");
quit;
'''


def rational_points(basis,ctx):
    # Lex order supplies an eliminant in each variable after the later
    # variables have been specialized. Taking every rational root is exhaustive.
    names = ctx.names()

    def solve(index,polys,chosen):
        if index<0:
            assert all(not f for f in polys)
            yield tuple(reversed(chosen))
            return
        g = fmpq_poly()
        for f in polys:
            if not f or any(d>0 for j,d in enumerate(f.degrees()) if j!=index):
                continue
            cf = {ex[index]:c for ex,c in f.to_dict().items()}
            g = g.gcd(fmpq_poly([cf.get(i,0) for i in range(max(cf)+1)]))
        assert g, (names,index)
        for factor,_ in g.factor()[1]:
            if factor.degree()!=1:
                continue
            value = -factor[0]/factor[1]
            yield from solve(index-1,[f.subs({names[index]:value}) for f in polys],
                             [*chosen,fraction(value)])

    return sorted(set(solve(len(names)-1,basis,[])))


def audit(point,key,ctx,spare=None):
    if ctx==MIRROR:
        t,*heads = point
        tau = root(t)
        if not tau:
            return []
        vals = [tau]
        for a in heads:
            vals.extend((a/tau,(t-a)/((1+a)*tau)))
    elif ctx in (*REDUCED,*REDUCED.values()):
        if ctx in (DKMS,DKMS_REDUCED):
            a,n,d,*_ = dkms_coordinates()
        else:
            a,n,d,*_ = piezas_coordinates(PIEZAS_RATIONAL if ctx in (PIEZAS_RATIONAL,PIEZAS_RATIONAL_REDUCED) else PIEZAS)
        from flint import fmpq

        substitutions = {name:fmpq(q.numerator,q.denominator) for name,q in zip(ctx.names(),point)}
        def at(f):
            g = f.subs(substitutions)
            assert g.is_constant()
            return fraction(g.to_dict().get((0,)*len(g.context().names()),0))
        scale = root(at(a))
        if not scale:
            return []
        if spare is not None:
            u,v = spare
            vals = [at(u)/(scale*at(v)),*[at(u)/(scale*at(v)) for u,v in zip(n[1:],d[1:])]]
        else:
            vals = [at(u)/(scale*at(v)) for u,v in zip(n,d)]
    else:
        vals = list(point)
    eq = equations(key)
    assert all((regular([vals[i] for i in b]) if k=="R" else pieces(vals,b))==0 for k,b in eq)
    assert all(vals[a]*vals[b]==-1 for i in key if (m:=ALL_MARKS[i])[0]=="Z" for a,b in (m[1],))
    if ctx==MIRROR:
        assert all(vals[i]+vals[j]==vals[0]*(1-vals[i]*vals[j]) for i,j in ((1,2),(3,4),(5,6)))
    roots = [root(1+a*b) for a,b in combinations(vals,2)]
    reasons = []
    if 0 in vals:
        reasons.append("zero entry")
    if len(set(vals))!=7:
        reasons.append(f"only {len(set(vals))} distinct entries")
    if any(w is None for w in roots):
        reasons.append(f"only {sum(w is not None for w in roots)} square radicands")
    zeros = {ALL_MARKS[i][1] for i in key if ALL_MARKS[i][0]=="Z"}
    if any(w==0 and edge not in zeros for edge,w in zip(combinations(range(7),2),roots)):
        reasons.append("undeclared zero radicand")
    induced_fours = set().union(*(atom(ALL_MARKS[i])[0] for i in key))
    if any(regular([vals[i] for i in block])!=0 for block in induced_fours):
        reasons.append("missing induced regular four")
    if ctx==MIRROR and root(1+vals[0]*vals[0]) is None:
        reasons.append("reflection axis is not strong")
    # The target permits a zero radicand and requires seven distinct nonzero entries.
    septuple = all(vals) and len(set(vals))==7 and all(w is not None for w in roots)
    return [dict(values=list(map(str,xs)),roots=[str(w) if w is not None else None for w in roots],
                 reasons=reasons,septuple=bool(septuple))
            for xs in (vals,[-x for x in vals]) if ctx!=PHYSICAL or xs is vals]


def solve_row(args):
    start = monotonic()
    record,budget,basis_method,piezas_chart = args
    key = tuple(record["key"])
    if proof := live_pruning().get(key):
        return dict(record,status="pruned",lemma=proof["lemma"],lean_file=proof["lean_file"],
                    proof_kind=proof.get("kind") or "lean")
    try:
        ctx,polys,poles,guards,spare = system(key,piezas_chart)
        if basis_method=="piezas-prs" and ctx==PIEZAS_RATIONAL_REDUCED:
            polys,eliminant = resultant_hints(ctx,polys,poles,guards)
            from flint import fmpq

            try:
                points = rational_points(polys,ctx)
            except AssertionError:
                points = None
            if points is not None:
                def admissible(point):
                    coordinates = tuple(fmpq(*q.as_integer_ratio()) for q in point)
                    return all(f(*coordinates) for f in (*poles,*guards))

                rational = [hit for point in points if admissible(point) for hit in audit(point,key,ctx,spare)]
                if any(hit["septuple"] for hit in rational):
                    return dict(record,status="partial",rational=rational,chart="piezas-rational",
                                seconds=round(monotonic()-start,3))
                remaining = budget-(monotonic()-start)-1.5
                counts = count_resultant_fibres(ctx,polys,eliminant,poles,guards,remaining) if remaining>0 else None
                if counts is not None:
                    degree,distinct = counts
                    return dict(record,status="complete",dimension=0 if degree else -1,degree=2*degree,
                                distinct=2*distinct,rational=rational,chart="piezas-rational",
                                spare_eliminated=True,seconds=round(monotonic()-start,3))
                return dict(record,status="partial",rational=rational,chart="piezas-rational",
                            spare_eliminated=True,seconds=round(monotonic()-start,3))
        status,out = singular(commands(ctx,polys,poles,guards,basis_method),budget)
    except Exception as exc:
        return dict(record,status="error",error=repr(exc),seconds=round(monotonic()-start,3))
    values = {}
    basis = []
    for line in out.splitlines():
        if line.startswith("@basis "):
            basis.append(line[7:])
        elif line.startswith(("@raw ","@chart ","@dimension ","@degree ","@distinct ")):
            fields = line[1:].split()
            if len(fields)!=2 or not fields[1].lstrip("-").isdigit():
                continue
            field,value = fields
            if field in ("raw","chart"):
                field += "_dimension"
            values[field] = int(value)
    if ctx!=PHYSICAL:
        for name in ("degree","distinct"):
            if name in values:
                values[name] *= 2
    result = dict(record,status=status,
                  chart=("mirror" if ctx==MIRROR else "dkms" if ctx in (DKMS,DKMS_REDUCED) else
                         "piezas-"+piezas_chart if ctx!=PHYSICAL else "physical"),
                  spare_eliminated=spare is not None,**values)
    if status=="error":
        result["error"] = out[-3000:]
    if "dimension" in values and (status=="complete" or "@lex_done" in out) and values["dimension"]<=0:
        if values["dimension"]<0:
            result.update(degree=0,distinct=0,rational=[])
        else:
            try:
                solutions = rational_points([fmpq_mpoly(s,ctx) for s in basis],ctx)
                result["rational"] = [r for point in solutions for r in audit(point,key,ctx,spare)]
                if status!="complete":
                    result["status"] = "partial"
            except Exception as exc:
                result.update(status="partial",error=str(exc),basis=basis)
    result["seconds"] = round(monotonic()-start,3)
    return result


def complexity(row):
    if row["kinds"].startswith(("P","D")):
        eq = equations(row["key"])
        blocks = [block for kind,block in eq if kind=="R"]
        forced_spare = (any(m[0]=="Z" and m[1][0]==0 for m in (ALL_MARKS[i] for i in row["key"])) or
                        any(0 in a and 0 not in b and len(a)==len(b) and set(a[1:]) < set(b)
                            for a,b in combinations(sorted(blocks),2)))
        return (4 if forced_spare else 5, max(8 if kind=="P" else 2*len(block) for kind,block in eq),
                sum(10 if kind=="P" else len(block)**2 for kind,block in eq))
    contextual,polys,*_ = system(tuple(row["key"]))
    return (len(contextual.names()),max((sum(f.degrees()) for f in polys if f),default=0),
            sum(len(f.to_dict()) for f in polys))


def solve_row_bounded(args):
    record,budget,method,_ = args
    if method!="piezas-prs":
        return solve_row(args)
    run = subprocess.run(["timeout","--kill-after=2s",f"{budget}s",sys.executable,__file__,"--single-row"],
                         input=json.dumps(args),text=True,capture_output=True,check=False)
    if run.returncode in (124,137):
        return dict(record,status="timeout",seconds=budget)
    if run.returncode:
        return dict(record,status="error",error=run.stderr[-3000:])
    return json.loads(run.stdout)


def main():
    if sys.argv[1:]==["--single-row"]:
        print(json.dumps(solve_row(json.load(sys.stdin))),flush=True)
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope",choices=("mirror","piezas","dkms","positive","all"),default="all")
    parser.add_argument("--key",nargs="+")
    parser.add_argument("--budget",type=int,default=30)
    parser.add_argument("--limit",type=int)
    parser.add_argument("--workers",type=int,choices=(1,2,3),default=3)
    parser.add_argument("--basis",choices=("std","slimgb","homogeneous-modular","mirror-pole-std","piezas-prs"),default="std")
    parser.add_argument("--piezas-chart",choices=("scale","rational"),default="scale")
    parser.add_argument("--skip-complete",action="store_true",help="Skip rows already solved in any exact output.")
    parser.add_argument("--skip-attempted",action="store_true",help="Skip rows present in any exact output.")
    parser.add_argument("--triage-only",action="store_true",help="Use only rows in the modular triage.")
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    census = json.loads((HERE/"five_mark_census.json").read_text())
    completed = set()
    if args.output.exists():
        completed = {tuple(row["key"]) for line in args.output.read_text().splitlines()
                     if (row:=json.loads(line))["status"]!="pruned"}
    completed.update(live_pruning())
    if args.skip_complete or args.skip_attempted:
        completed.update(tuple(r["key"]) for path in HERE.glob("five_mark_exact*.jsonl")
                         for line in path.read_text().splitlines()
                         if (r:=json.loads(line))["status"]=="complete"
                         or args.skip_attempted and r["status"]!="pruned")
    triage = read_triage()
    priority = {"all_primes_positive":0,"mixed":1,"triage_empty":2}

    def priority_of(row):
        record = triage.get(tuple(row["key"]))
        return priority[record["triage_class"]] if record else 1

    rows = [r for r in census if not r["excluded"] and tuple(r["key"]) not in completed
            and (not args.triage_only or tuple(r["key"]) in triage)
            and (not args.key or ",".join(map(str,r["key"])) in args.key)
            and ((args.scope=="positive" and r["D"]>0) or (r["D"]==0 and (
                 args.scope=="all" or args.scope=="mirror" and r["kinds"].startswith("F")
                 or args.scope=="piezas" and r["kinds"].startswith("P")
                 or args.scope=="dkms" and r["kinds"].startswith("D"))))]
    rows.sort(key=lambda r:(priority_of(r),r["D"]>0,complexity(r),r["key"]))
    if args.limit is not None:
        rows = rows[:args.limit]
    print("QUEUED",len(rows),flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool, args.output.open("a") as out:
        for rank,group in groupby(rows,priority_of):
            jobs = [pool.submit(solve_row_bounded,(r,args.budget,args.basis,args.piezas_chart)) for r in group]
            print("PRIORITY",rank,"ROWS",len(jobs),flush=True)
            for job in as_completed(jobs):
                r = job.result()
                out.write(json.dumps(r)+"\n")
                out.flush()
                print(r["key"],r["status"],r.get("dimension"),r.get("degree"),
                      len(r["rational"]) if "rational" in r else None,flush=True)
                for hit in r.get("rational",[]):
                    if hit["septuple"]:
                        print("SEPTUPLE",hit,flush=True)
                        pool.shutdown(wait=False,cancel_futures=True)
                        subprocess.run([sys.executable,str(HERE.parent/"lean"/"make_submission.py"),
                                        *hit["values"],"--out",str(HERE/"FiveMarkSubmission.lean")],
                                       check=True)
                        return


if __name__=="__main__":
    main()
