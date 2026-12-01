"""Normalized mirror models and guarded exact rational fibre recovery."""

import argparse
from ast import literal_eval
from functools import lru_cache
from fractions import Fraction
from itertools import combinations,permutations
import json
from math import isqrt
from pathlib import Path
import sys

from cypari2 import Pari

HERE = Path(__file__).resolve().parent
REFL = HERE.parent / "refl"
sys.path.insert(0, str(REFL))
from exceptional_reflection import ALL_MARKS, G, PER, forces, orbit

# Exceptional fibres checked in disproof/mirror_collision_fibres.py.
COLLISION_COMPONENTS = {
    (560,601,603): ("y^2",(8,16)),
    (560,601,604): ("x*(1+2*y-y^2-x)/y^2",(8,12)),
    (560,601,607): ("x*(1+2*y-y^2-x)/y^2",(8,12)),
    (560,601,608): ("y^2",(8,16)),
    (560,610,614): ("x",(10,16)),
}


def target_rows():
    rows = json.loads((REFL / "exceptional_jet_rows.json").read_text())
    return [tuple(row["key"]) for row in rows
            if row["Cinc"] == 0
            and (row["smooth_boundary"] is not None or row["key"] == [560, 610, 613])]


def key_name(row):
    return ",".join(map(str, row))


def sieve_input():
    rows = target_rows()
    print(56, len(rows))
    print(*(sum(1 << j for j in ALL_MARKS[i][1]) for i in range(560, 616)))
    for row in rows:
        images = sorted(orbit(row))
        print(len(images))
        for image in images:
            print(*(i-560 for i in image))


def root(q):
    if q < 0:
        return None
    a = isqrt(q.numerator)
    b = isqrt(q.denominator)
    return Fraction(a, b) if a*a == q.numerator and b*b == q.denominator else None


def verify(t, L, normalized):
    """Return seven entries and all square roots on the ordinary chart."""
    if not t or L*(1+t*t) != 1 or root(1+t*t) is None:
        return None
    values = [t]
    for U in normalized:
        if not U:
            return None
        values.extend(((U-L)/(L*t), (L/U-L)/(L*t)))
    if len(set(values)) != 7 or not all(values):
        return None
    witnesses = [root(1+a*b) for a,b in combinations(values, 2)]
    if not all(witnesses):
        return None
    return list(map(str, values)), list(map(str, witnesses))


def regular(values, row):
    values = list(map(Fraction, values))
    for i in row:
        e = elementary([values[j] for j in ALL_MARKS[i][1]])
        h = e[1] - (e[5] if len(e)==6 else 0)
        if h*h != 4*(1+e[2]+e[4]):
            return False
    return True


def elementary(entries):
    e = [1]
    for a in entries:
        e = [u+a*v for u,v in zip(e+[0], [0]+e)]
    return e


class Models:
    def __init__(self):
        self.pari = Pari()
        self.pari.allocatemem(128_000_000, 1_000_000_000, silent=True)
        self.pari.default("nbthreads",1)
        p = self.pari
        self.w, self.v, self.u, self.L, self.x, self.y = (p(n) for n in ("w","v","u","L","x","y"))

    @lru_cache(None)
    def mark(self, idx):
        w,v,u,L = self.w,self.v,self.u,self.L
        entries = [(1-L,1), (u-L,1), (L-L*u,u), (v-L,1),
                   (L-L*v,v), (w-L,1), (L-L*w,w)]
        e = [1]
        for j in ALL_MARKS[idx][1]:
            n,d = entries[j]
            e = [d*a+n*b for a,b in zip(e+[0], [0]+e)]
        D = L*(1-L)
        common = e[0]*(D**2*e[0]+D*e[2]+e[4])
        if len(e) == 5:
            poly = D*e[1]**2 - 4*common
        else:
            poly = (D**2*e[1]-e[5])**2 - 4*D**3*common
        return self.strip(poly, w,v,u,L,1-L)

    def strip(self, poly, *units):
        if not poly:
            return poly
        for unit in units:
            while True:
                q, r = self.pari.divrem(poly, unit, unit.variable()) if unit.type() == "t_POL" else (poly/unit,0)
                if r:
                    break
                poly = q
        return poly

    @lru_cache(None)
    def anchored_mark(self, idx):
        x,y,L,w = self.x,self.y,self.L,self.w
        f = self.mark(idx).subst(self.u, x).subst(self.v, y*y)
        axis = x*(1+2*y-y*y-x)
        f = f.subst(L, axis)
        return self.strip(f, w,x,y,1+2*y-y*y-x,1-axis)

    def anchored_plane(self, row, factor):
        if row[0] != 560:
            raise ValueError(row)
        f,g = map(self.anchored_mark, row[1:])
        res = self.pari.polresultant(f,g,self.w)
        model = {"row": row, "remaining": [str(f),str(g)], "resultant": str(res)}
        if not res or not factor:
            return model
        factors, multiplicities = self.pari.factor(res)
        model["factors"] = [
            {"degree": [int(h.poldegree(v)) for v in (self.x,self.y)],
             "power": int(n), "factor": str(h)}
            for h,n in zip(factors,multiplicities)]
        return model

    def swap_invariant_mark(self, idx):
        M,L,v,w = self.u,self.L,self.v,self.w
        indices = ALL_MARKS[idx][1]
        assert (1 in indices)==(2 in indices)
        e = [1,M-2*L,L-L*M+L*L] if 1 in indices else [1]
        entries = {0:(1-L,1),3:(v-L,1),4:(L-L*v,v),
                   5:(w-L,1),6:(L-L*w,w)}
        for j in indices:
            if j in (1,2):
                continue
            n,d = entries[j]
            e = [d*a+n*b for a,b in zip(e+[0],[0]+e)]
        D = L*(1-L)
        common = e[0]*(D**2*e[0]+D*e[2]+e[4])
        f = D*e[1]**2-4*common if len(e)==5 else (D**2*e[1]-e[5])**2-4*D**3*common
        return self.strip(f,L,1-L,v,w)

    def swap_quotient(self, row):
        p,M,L,v,w,y = self.pari,self.u,self.L,self.v,self.w,self.y
        forms = [self.swap_invariant_mark(i) for i in row]
        if row[0]==560:
            f,g = [f.subst(M,1+2*y-y*y).subst(v,y*y) for f in forms[1:]]
            resultant = p.polresultant(f,g,w)
            return {"row":row,"invariant":"u = U+L/U","projection":["L","y"],
                    "relation":"u = 1+2*y-y^2","remaining":list(map(str,(f,g))),
                    "resultant":str(resultant)}
        f,g,h = forms
        assert f.poldegree(w)==0
        middle = p.polresultant(g,h,w)
        return {"row":row,"invariant":"u = U+L/U","projection":["L","u"],
                "remaining":list(map(str,forms)),"resultant_variable":"v",
                "resultant_of":list(map(str,(f,middle)))}

    def unanchored_plane(self, row):
        """Return a compact exact resultant in (L,X), with reconstruction."""
        p = self.pari
        axis = self.L
        variables = (self.u,self.v,self.w)
        forms = [self.mark(i) for i in row]
        guards = self.guards(axis)
        forms = [self.saturate_polynomial(f,guards) for f in forms]
        choices = []
        for X,Y,Z in permutations(variables):
            ds = [(f.poldegree(Y),f.poldegree(Z)) for f in forms]
            estimate = sum(a*d+b*c for ((a,b),(c,d)) in combinations(ds,2))
            choices.append((estimate,X,Y,Z))
        for _,X,Y,Z in sorted(choices,key=lambda item:item[0]):
            middle = self.constraints(forms,Z)
            drop_guards = [g for g in guards if g.poldegree(Z)<=0]
            middle = [self.saturate_polynomial(f,drop_guards) for f in middle]
            constraints = [f for f in middle if f.poldegree(Y)==0]
            pairs = sorted(combinations(middle,2),key=lambda fg:
                           fg[0].poldegree(Y)*fg[1].poldegree(Y))
            for f,g in pairs:
                # Specialization is a cheap check that the displayed
                # resultant is a nonzero polynomial over Q(L,X).
                if f.poldegree(Y)==0 or g.poldegree(Y)==0:
                    continue
                a,b = (h.subst(axis,p("2/3")).subst(X,p("5/11")) for h in (f,g))
                if (a.poldegree(Y)==f.poldegree(Y) and b.poldegree(Y)==g.poldegree(Y)
                        and p.polresultant(a,b,Y)):
                    return {"row":row,"projection":[str(axis),str(X)],
                            "middle_variable":str(Y),"last_variable":str(Z),
                            "resultant_of":[str(f),str(g)],"remaining":list(map(str,forms))}
            if constraints:
                return {"row":row,"projection":[str(axis),str(X)],
                        "middle_variable":str(Y),"last_variable":str(Z),
                        "plane":str(constraints[0]),"remaining":list(map(str,forms))}
        return {"row":row,"remaining":list(map(str,forms)),"projection":None}

    def roots(self, f, v):
        if f == 0 or f.poldegree(v) <= 0:
            return []
        factors = self.pari.factor(f)[0]
        return [Fraction(str(-g.polcoef(0,v)/g.polcoef(1,v)))
                for g in factors if g.poldegree(v) == 1]

    def guards(self, axis):
        guards = []
        variables = (self.u,self.v,self.w)
        for i,u in enumerate(variables):
            guards.extend((u,u-axis,u-1,u*u-axis))
            for v in variables[:i]:
                guards.extend((u-v,u*v-axis))
        return guards

    def saturate_polynomial(self, f, guards):
        if not f:
            return f
        for guard in guards:
            while True:
                g = self.pari.gcd(f,guard)
                if not any(g.poldegree(v)>0 for v in g.variables()):
                    break
                f /= g
        return f

    @lru_cache(None)
    def anchored_exclusions(self, row):
        x,y = self.x,self.y
        v = 1+2*y-y*y-x
        if row in COLLISION_COMPONENTS:
            spoke,degrees = COLLISION_COMPONENTS[row]
            data = json.loads((HERE/f"mirror_{key_name(row).replace(',', '_')}.json").read_text())
            p = self.pari
            common = p.gcd(*(p(f).subst(self.w,p(spoke)).numerator() for f in data["remaining"]))
            factors = p.factor(common)[0]
            excluded, = (f for f in factors if (f.poldegree(x),f.poldegree(y))==degrees)
            return (excluded,)
        if row in ((560,601,614),(560,601,615)):
            u = x if row[-1]==614 else v
            return (u-(1+y)**2,(u+y*y-y)**2-u)
        if row==(560,603,610):
            return (v-y,)
        if row==(560,604,610):
            return (x-y,)
        if row==(560,610,613):
            factors = json.loads((HERE/"mirror_560_610_613_swap_factors.json").read_text())
            small, = (self.pari(f) for f,_,dl,dy in factors if (dl,dy)==(6,16))
            return (small.subst(self.L,x*v),)
        return ()

    @lru_cache(None)
    def paired_exclusions(self, row):
        if row not in ((580,596,612),(580,596,613)):
            return ()
        l,v = self.x,self.v
        zero_edge = l*l+v*v-2*v
        elliptic = l**4+2*l**3+(1-5*v)*l*l+(4*v*v-6*v)*l-4*v**3+8*v*v-v
        if row==(580,596,613):
            elliptic = v**3*elliptic.subst(v,l*l/v)
        return zero_edge,elliptic

    def excluded_paired_lift(self, row, L, U, V):
        excluded = self.paired_exclusions(row)
        if not (excluded and U and V):
            return False
        a,b = 2-U-L/U,2-V-L/V
        if not b:
            return True
        if not a+b:
            return False
        l = (a-b)/(a+b)
        return l*l==L and any(not f.subst(self.x,str(l)).subst(self.v,str(V)) for f in excluded)

    @lru_cache(None)
    def compact_exclusions(self, row, X):
        if row==(565,610,613):
            assert X==self.u
            # The compact collision certificate excludes the entire small plane.
            path = HERE.parent/"disproof"/"mirror_compact_planes.json"
            small = json.loads(path.read_text())["565_610_613"]["20x28_0"]
            return (self.pari(small),)
        if row not in ((581,601,613),(581,601,614),(581,601,615),
                       (581,602,613),(581,602,614),(581,602,615)):
            return ()
        L = self.L
        excluded = [L+X*X-2*X]
        if row in ((581,601,615),(581,602,614)):
            excluded.extend((
                L**2+4*L*X**2+4*L*X+4*X**4-8*X**3+4*X**2,
                L**2+4*L*X**2-2*L*X+4*X**4-8*X**3+X**2,
                L**4-6*L**3*X+13*L**2*X**2+4*L*X**4-12*L*X**3+4*X**6-8*X**5+4*X**4,
            ))
        elif row in ((581,601,614),(581,602,615)):
            # The checked plane uses r=L/X. Clear the denominator X^8.
            rows = disproof_plane_matrix("Mirror581Plane")
            excluded.append(sum(c*L**i*X**(8-i+j) for j,coeffs in enumerate(rows)
                                for i,c in enumerate(coeffs) if c))
        else:
            rows = disproof_plane_matrix("MirrorNormPlane")
            if row==(581,601,613):
                excluded.append(sum(c*L**i*X**j for j,coeffs in enumerate(rows)
                                    for i,c in enumerate(coeffs) if c))
            else:
                # The mate swap replaces X by L/X.
                degree = len(rows)-1
                excluded.append(sum(c*L**(i+j)*X**(degree-j) for j,coeffs in enumerate(rows)
                                    for i,c in enumerate(coeffs) if c))
        return tuple(excluded)

    def constraints(self, ff, variable):
        """Necessary conditions for a common finite root in variable."""
        p = self.pari
        fixed, active = [], []
        for f in ff:
            if not f:
                continue
            (active if f.poldegree(variable)>0 else fixed).append(f)
        for a,b in combinations(active,2):
            r = p.polresultant(a,b,variable)
            if r:
                fixed.append(r)
        if len(active)==3 and len(fixed)<2:
            a,b,c = active
            for k in (1,2):
                r = p.polresultant(a,b+k*c,variable)
                if r:
                    fixed.append(r)
        return fixed

    def rational_fibre(self, row, t):
        p,u,v,w = self.pari,self.u,self.v,self.w
        L = 1/(1+t*t)
        axis = p(str(L))
        guards = self.guards(axis)
        ff = [self.saturate_polynomial(self.mark(idx).subst(self.L,axis),guards)
              for idx in row]
        vv = self.constraints(ff,w)
        guards2 = [h for h in guards if h.poldegree(w)<=0]
        vv = [self.saturate_polynomial(f,guards2) for f in vv]
        uu = self.constraints(vv,v)
        F = p(0)
        for f in uu:
            F = p.gcd(F,f)
        if not F:
            return False,[]
        compact_skip = ()
        if row[0]==581 or row==(565,610,613):
            X,*_ = self.compact_model(row)
            compact_skip = [f.subst(self.L,axis) for f in self.compact_exclusions(row,X)]
            if X==u:
                F = self.saturate_polynomial(F,compact_skip)
                compact_skip = ()
        anchored_skip = self.anchored_exclusions(row)
        complete, hits = True,[]
        for U in self.roots(F,u):
            if not U or root(U) is None or U in (L,1) or U*U==L:
                continue
            fixed = [f.subst(u,p(str(U))) for f in ff]
            G = p(0)
            for f in self.constraints(fixed,w):
                G = p.gcd(G,f)
            if not G:
                complete = False
                continue
            for V in self.roots(G,v):
                if not V or root(V) is None or V in (L,1,U) or V*V==L or U*V==L:
                    continue
                if compact_skip:
                    coord = U if X==u else V
                    if X in (u,v) and any(not f.subst(X,str(coord)) for f in compact_skip):
                        continue
                if anchored_skip:
                    y = (U+L/U+V-1)/2
                    if any(not f.subst(self.x,str(U)).subst(self.y,str(y)) for f in anchored_skip):
                        continue
                if self.excluded_paired_lift(row,L,U,V):
                    continue
                H = p(0)
                for f in fixed:
                    H = p.gcd(H,f.subst(v,p(str(V))))
                if not H:
                    complete = False
                    continue
                for W in self.roots(H,w):
                    if not W or root(W) is None:
                        continue
                    decoded = verify(t,L,(U,V,W))
                    if decoded and regular(decoded[0], row):
                        hits.append(decoded)
        return complete,hits

    @lru_cache(None)
    def compact_model(self, row):
        p = self.pari
        path = HERE/f"mirror_{key_name(row).replace(',', '_')}.json"
        data = json.loads(path.read_text())
        _,X = map(p,data["projection"])
        Y,Z = (p(data[k]) for k in ("middle_variable","last_variable"))
        forms = [p(f) for f in data["remaining"]]
        middle = [p(f) for f in data.get("resultant_of",[data.get("plane")])]
        return X,Y,Z,forms,middle

    def compact_fibre(self, row, t):
        p = self.pari
        X,Y,Z,forms,middle = self.compact_model(row)
        L = 1/(1+t*t)
        axis = p(str(L))
        polys = [f.subst(self.L,axis) for f in middle]
        if not all(polys):
            return self.rational_fibre(row,t)
        polys = [f/f.content() for f in polys]
        F = p.polresultant(*polys,Y) if len(polys)==2 else polys[0]
        if not F:
            return self.rational_fibre(row,t)
        F = self.saturate_polynomial(F,(X,X-1,X-axis,X*X-axis))
        excluded = [f.subst(self.L,axis) for f in self.compact_exclusions(row,X)]
        F = self.saturate_polynomial(F,excluded)
        complete,hits = True,[]
        for x in self.roots(F,X):
            if not root(x):
                continue
            x0 = p(str(x))
            G = p(0)
            for f in polys:
                G = p.gcd(G,f.subst(X,x0))
            if not G:
                complete = False
                continue
            for y in self.roots(G,Y):
                if not root(y) or y in (1,L,x) or x*y==L or y*y==L:
                    continue
                y0 = p(str(y))
                H = p(0)
                for f in forms:
                    H = p.gcd(H,f.subst(self.L,axis).subst(X,x0).subst(Y,y0))
                if not H:
                    complete = False
                    continue
                for z in self.roots(H,Z):
                    if not root(z):
                        continue
                    coords = {str(X):x,str(Y):y,str(Z):z}
                    if self.excluded_paired_lift(row,L,coords["u"],coords["v"]):
                        continue
                    decoded = verify(t,L,tuple(coords[name] for name in ("u","v","w")))
                    if decoded and regular(decoded[0], row):
                        hits.append(decoded)
        return complete,hits


@lru_cache(None)
def disproof_plane_matrix(name):
    source = (HERE.parent/"lean"/"Disproof"/f"{name}.lean").read_text()
    matrix = source.split("def plane := matrix ",1)[1].split("\n\n",1)[0].strip()
    return literal_eval(matrix)


def exact_axes(model, source, requested, max_count, height):
    rows = target_rows()
    targets = {rows.index(row):[] for row in rows
               if not requested or key_name(row) in requested.split(";")}
    with open(source) as handle:
        for line in handle:
            a,b,mask = map(int,line.split())
            if height is not None and max(a,b)>height:
                continue
            for i,out in targets.items():
                if (mask>>i)&1:
                    out.append((a,b))
    for i, axes in sorted(targets.items(), key=lambda item:len(item[1])):
        row = rows[i]
        good = missed = hits = 0
        for a,b in sorted(axes, key=lambda pair:max(pair))[:max_count]:
            t = Fraction(a,b)
            try:
                if row[0]==560:
                    complete,values = model.rational_fibre(row,t)
                else:
                    complete,values = model.compact_fibre(row,t)
            except Exception as exc:
                print("failure",key_name(row),t,type(exc).__name__,exc,flush=True)
                complete,values = False,[]
            if not complete:
                missed += 1
                print("unresolved",key_name(row),t,flush=True)
            else:
                good += 1
            for values, witnesses in values:
                hits += 1
                print("SEPTUPLE",key_name(row),values,witnesses,flush=True)
        print("ROW",key_name(row),"survivors",len(axes),"solved",good,
              "unresolved",missed,"septuples",hits,"height",height,flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("command", choices=["input", "models", "unanchored", "swaps", "axes", "symmetries"])
    ap.add_argument("--row")
    ap.add_argument("--factor", action="store_true")
    ap.add_argument("--source", default=HERE/"mirror_axis_499_survivors.txt")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--height", type=int)
    args = ap.parse_args()
    if args.command == "input":
        sieve_input()
        return
    if args.command == "symmetries":
        m = Models()
        rows = {}
        for row in target_rows():
            assert all(any(m.mark(j)==m.mark(i) for i in row) for j in forces(row))
            images = [tuple(sorted(mapping[i] for i in forces(row))) for mapping in PER]
            stabilizer = [g for g,image in zip(G,images) if image==tuple(forces(row))]
            rows[key_name(row)] = {"orbit":min(images),"stabilizer":stabilizer}
        print(json.dumps(rows,indent=2))
        return
    m = Models()
    if args.command == "axes":
        exact_axes(m,args.source,args.row,args.limit,args.height)
        return
    for row in target_rows():
        if args.row and key_name(row) != args.row:
            continue
        filename = HERE / f"mirror_{key_name(row).replace(',', '_')}.json"
        if args.command == "swaps":
            if row not in ((560,610,613),(580,596,612),(580,596,613)):
                continue
            model = m.swap_quotient(row)
            filename.with_stem(filename.stem+"_swap").write_text(json.dumps(model))
            print(key_name(row),model["projection"],flush=True)
            continue
        if args.command == "unanchored":
            if row[0] == 560:
                continue
            model = m.unanchored_plane(row)
            print(key_name(row),model["projection"],flush=True)
            filename.write_text(json.dumps(model))
            continue
        if row[0] != 560:
            continue
        model = m.anchored_plane(row, args.factor)
        f = m.pari(model["resultant"])
        print(key_name(row), [int(f.poldegree(v)) for v in (m.x,m.y)],
              [h["degree"] for h in model.get("factors", [])], flush=True)
        filename.write_text(json.dumps(model))


if __name__ == "__main__":
    main()
