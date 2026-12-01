"""Recover integer plane factors from rational fibres, certifying every division and irreducibility."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
from flint import fmpz_poly
from four_resultant_divisors import C
from four_factored_resultant import irreducible_factors

def specialize(f,y):
    values=f.subs({'r':y}).to_dict()
    return fmpz_poly([values.get((i,0),0) for i in range(max((i for i,j in values),default=-1)+1)])

def irreducible_fibre(f,y):
    a=specialize(f,y)
    fs=a.factor()[1] if a.degree()==f.degrees()[0] else []
    return len(fs)==1 and fs[0][1]==1

def recover(f):
    # The caller removed all content in each variable. A full-degree
    # irreducible specialization then certifies irreducibility over Q.
    dk,dr=map(int,f.degrees())
    if dk<40 or len(f.coeffs())<5000:return irreducible_factors(f)
    terms=f.to_dict();lc=fmpz_poly([terms.get((dk,j),0) for j in range(dr+1)]);del terms
    content,lf=lc.factor();content=abs(int(content))
    def sample(y):
        at=specialize(f,y)
        if at.degree()!=dk:return
        unit,fac=at.factor();by=defaultdict(list)
        for g,n in fac:by[g.degree(),n].append(g)
        slots={}
        for (d,e),polys in by.items():
            if len(polys)>1:
                polys.sort(key=lambda g:(Fraction(int(g[d-1]),int(g[d])),Fraction(int(g[0]),int(g[d])),tuple(g.coeffs())))
            for i,g in enumerate(polys):slots[d,e,i]=g
        return y,abs(int(unit)),slots
    initial=[v for y in range(11,18) if (v:=sample(y))]
    if not initial:return irreducible_factors(f)
    signature=Counter(tuple(sorted(v[2])) for v in initial).most_common(1)[0][0]
    initial=[v for v in initial if tuple(sorted(v[2]))==signature]
    if len(signature)==1 and signature[0][1]==1:return [(f,1)]
    slots=list(signature);largest=max(slots,key=lambda slot:slot[0]*slot[1])
    inputs=list(initial);remaining=f;found=[]
    exps={slot:[None]*len(lf) for slot in slots}
    def observe(data):
        y,unit,values=data;vs=[abs(int(g(y))) for g,n in lf]
        for i,z in enumerate(vs):
            bad=unit*content*prod(v for j,v in enumerate(vs) if i!=j)
            if not z or not bad:continue
            while (g:=gcd(z,bad))>1:z//=g
            if z<=1:continue
            # Every prime of z occurs only in this factor of lc(y) and
            # does not divide the content of F(U,y). Its entire exponent
            # in each primitive specialized factor comes from this lc factor.
            for slot,h in values.items():
                if exps[slot][i] is not None:continue
                c=abs(int(h.leading_coefficient()));e=0
                while c%z==0:c//=z;e+=1
                if gcd(c,z)==1 and e<=lf[i][1]:exps[slot][i]=e
    for data in inputs:observe(data)
    ys=iter(range(18,18+min(dr+45,350)))
    def append_next():
        for y in ys:
            v=sample(y)
            if v and tuple(sorted(v[2]))==signature:
                observe(v);inputs.append(v);return True
        return False
    while any(None in exps[s] for s in slots if s!=largest) and len(inputs)<45:
        if not append_next():break
    states={}
    for slot in slots:
        if slot==largest or None in exps[slot]:continue
        lead=fmpz_poly([content])
        for (g,_),e in zip(lf,exps[slot]):lead*=g**e
        states[slot]=(lead,fmpz_poly([1]),[fmpz_poly() for _ in range(slot[0]+1)])
    at_index=0
    while states and (at_index<len(inputs) or append_next()):
        y,_,values=inputs[at_index];at_index+=1
        for slot,(lead,mod,cols) in list(states.items()):
            spec=values[slot];top=int(spec.leading_coefficient());scale=int(lead(y))
            target,rem=divmod(spec*scale,fmpz_poly([top]))
            if rem:continue
            deltas=[v-target[i] for i,v in enumerate(c(y) for c in cols)]
            if not any(deltas) and mod.degree()>=2:
                data={(i,j):v for i,c in enumerate(cols) for j,v in enumerate(c.coeffs()) if v}
                h=C.from_dict(data).primitive()[1]
                if h.leading_coefficient()<0:h=-h
                if h.degrees()[0]!=slot[0]:continue
                # h specializes to the recorded single irreducible polynomial.
                # All factors of remaining are primitive in the parameter.
                q,rem=divmod(remaining,h)
                if not rem:
                    n=0
                    while not rem:
                        remaining=q;n+=1
                        q,rem=divmod(remaining,h)
                    found.append((h,n));del states[slot]
                    print('certified fibre factor',h.degrees(),n,flush=True)
                continue
            my=mod(y)
            if any(z%my for z in deltas):continue
            states[slot]=(lead,mod*fmpz_poly([-y,1]),[c-mod*(z//my) for c,z in zip(cols,deltas)])
        if len(found)==len(slots)-1:break
    if remaining.is_constant():return found
    for y,_,_ in initial:
        if irreducible_fibre(remaining,y):return [*found,(remaining,1)]
    return [*found,*irreducible_factors(remaining)]
