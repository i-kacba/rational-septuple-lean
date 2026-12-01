"""Use the paired R4 ratio to search the two first-pair swap quotients."""

import argparse
from fractions import Fraction
import json

from sympy import primerange
from mirror_models import HERE,Models,key_name,regular,root,target_rows,verify


def paired_plane(m,row):
    p,l,v,w,M,L = m.pari,m.x,m.v,m.w,m.u,m.L
    d = (1-l)*v
    n = 2*d-(1+l)*(2*v-v*v-l*l)
    forms = []
    for i in row[1:]:
        h = m.swap_invariant_mark(i).subst(L,l*l)
        degree = int(h.poldegree(M))
        f = sum(h.polcoef(j,M)*n**j*d**(degree-j) for j in range(degree+1))
        forms.append(m.strip(f,w,v,l,1-l,1+l))
    R = p.polresultant(*forms,w)
    R = m.saturate_polynomial(R,(l,1-l,1+l,v,v-1,v-l*l,v*v-l*l,
                                  n*n-4*l*l*d*d))
    return R,forms


def residues(m,R,maxprime):
    p,l,v = m.pari,m.x,m.v
    dv = R.poldegree(v)
    for q in reversed(list(primerange(3,maxprime+1))):
        pp = R*p.Mod(1,q)
        square = {u*u%q for u in range(q)}
        allowed = {q}
        for r in range(q):
            f = pp.subst(l,r)
            if not f or (q%4==1 and f.poldegree(v)<dv):
                allowed.add(r)
                continue
            if f.poldegree(v)>0 and any(int(z.lift()) in square for z in p.polrootsmod(f,q)):
                allowed.add(r)
        yield q,allowed


def fibre(m,R,forms,row,t,l):
    p,x,v,w = m.pari,m.x,m.v,m.w
    L = l*l
    r = p(str(l))
    F = R.subst(x,r)
    if not F:
        return m.compact_fibre(row,t)
    complete,hits = True,[]
    for V in m.roots(F,v):
        if not root(V) or V in (L,1) or V*V==L:
            continue
        M = 2-(1+l)/(1-l)*(2-V-L/V)
        disc = root(M*M-4*L)
        if not disc:
            continue
        G = p.gcd(*(f.subst(x,r).subst(v,p(str(V))) for f in forms))
        if not G:
            complete = False
            continue
        for W in m.roots(G,w):
            for U in ((M+disc)/2,(M-disc)/2):
                out = verify(t,L,(U,V,W))
                if out and regular(out[0],row):
                    hits.append(out)
    return complete,hits


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--maxprime", type=int, default=997)
    ap.add_argument("--source", default=HERE/"mirror_axis_997_survivors.txt")
    args = ap.parse_args()
    m = Models()
    with open(args.source) as source:
        entries = [tuple(map(int,line.split())) for line in source]
    rows = target_rows()
    for row in ((580,596,612),(580,596,613)):
        i = rows.index(row)
        R,forms = paired_plane(m,row)
        p,x,v = m.pari,m.x,m.v
        R /= R.content()
        assert R
        data = {"row":row,"projection":["x","v"],
                "coordinates":"x = +/- sqrt(L), v = V",
                "resultant":str(R),"remaining":list(map(str,forms))}
        (HERE/f"mirror_{key_name(row).replace(',', '_')}_paired.json").write_text(json.dumps(data))
        R = m.saturate_polynomial(R,m.paired_exclusions(row))
        print("model",key_name(row),R.poldegree(x),R.poldegree(v),flush=True)
        mod = list(residues(m,R,args.maxprime))
        solved = unresolved = septuples = cases = 0
        for a,b,mask in entries:
            if not mask>>i&1:
                continue
            t = Fraction(a,b)
            ls = root(1/(1+t*t))
            for l in (ls,-ls):
                cases += 1
                n,d = l.numerator,l.denominator
                if any((n*pow(d,-1,q)%q if d%q else q) not in allowed for q,allowed in mod):
                    continue
                complete,hits = fibre(m,R,forms,row,t,l)
                solved += int(complete)
                unresolved += int(not complete)
                for values,witnesses in hits:
                    septuples += 1
                    print("SEPTUPLE",key_name(row),values,witnesses,flush=True)
        print("ROW",key_name(row),"signed fibres",cases,"solved",solved,
              "unresolved",unresolved,"septuples",septuples,flush=True)


if __name__ == "__main__":
    main()
