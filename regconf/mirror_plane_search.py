"""Search normalized-square projection X of the anchored mirror planes."""

import argparse
from fractions import Fraction
from itertools import chain
import json
from math import gcd,isqrt
import subprocess

from sympy import primerange
from mirror_models import HERE,Models,key_name,regular,root,target_rows,verify


def shape(m,row):
    p,x,y,w = m.pari,m.x,m.y,m.w
    data = json.loads((HERE/f"mirror_{key_name(row).replace(',', '_')}.json").read_text())
    P = p(data["resultant"])
    L = x*(1+2*y-y*y-x)
    if not P:
        raise ValueError(f"{row}: no nonzero plane eliminant")
    P = m.saturate_polynomial(P,(x,y,L,1-L,x-1,y*y-1,x-L,y*y-L,x*x-L,
                                  y**4-L,x-y*y,x*y*y-L))
    P = m.saturate_polynomial(P,m.anchored_exclusions(row))
    return P,L,[p(f) for f in data["remaining"]]


def residues(m,P,maxprime):
    p,x,y = m.pari,m.x,m.y
    dx,dy = (int(P.poldegree(v)) for v in (x,y))
    for q in reversed(list(primerange(3,maxprime+1))):
        pp = P*p.Mod(1,q)
        squares = {i*i%q for i in range(q)}
        good = set()
        for a in squares-{0}:
            f = pp.subst(x,a)
            if q%4==1 and f.poldegree(y)<dy:
                # y could reduce to infinity.
                good.add(a)
                continue
            if not f:
                good.add(a)
                continue
            for b0 in (p.polrootsmod(f,q) if f.poldegree(y)>0 else ()):
                b = int(b0.lift())
                L = a*(1+2*b-b*b-a)%q
                if L in squares and (1-L)%q in squares:
                    good.add(a)
                    break
        # When X reduces to zero the signed coordinate y can have a pole.
        good.add(0)
        if q%4==1:
            good.add(q)
        yield q,good


def survive_x(bounds, tables):
    tables = sorted(tables,key=lambda item:len(item[1])/(item[0]+1))
    for b in range(1,bounds+1):
        masks = []
        for q,good in tables:
            if b%q==0:
                if q not in good:
                    break
                masks.append((q,set(range(1,q))))
                continue
            masks.append((q,{a for a in range(q) if (a*pow(b,-1,q))**2%q in good}))
        else:
            for a in range(1,min(bounds,isqrt(2*b*b))+1):
                if all(a%q in good for q,good in masks) and gcd(a,b)==1:
                    yield Fraction(a*a,b*b)


def survive_y(m,P,height,maxprime):
    p,x,y = m.pari,m.x,m.y
    dx = int(P.poldegree(x))
    path = HERE/"mirror_y_residues.txt"
    with path.open("w") as out:
        for q in primerange(3,maxprime+1):
            pp = P*p.Mod(1,q)
            square = {a*a%q for a in range(q)}
            allowed = []
            for b in range(q):
                f = pp.subst(y,b)
                ok = not f or (q%4==1 and f.poldegree(x)<dx)
                if not ok and f.poldegree(x)>0:
                    for a0 in p.polrootsmod(f,q):
                        a = int(a0.lift())
                        L = a*(1+2*b-b*b-a)%q
                        if a in square and L in square and (1-L)%q in square:
                            ok = True
                            break
                allowed.append(str(int(ok)))
            allowed.append(str(int(q%4==1)))
            print(q,"".join(allowed),file=out)
    with subprocess.Popen([HERE/"projection_sieve",str(height),str(height),path],
                          text=True,stdout=subprocess.PIPE) as run:
        for line in run.stdout:
            Y = Fraction(*map(int,line.split()))
            if -Fraction(1,2)<Y<Fraction(5,2):
                yield Y
        if run.wait():
            raise RuntimeError(f"Sieve exited with code {run.returncode}")


def decode(m,P,L,forms,row,X):
    p,x,y,w = m.pari,m.x,m.y,m.w
    F = P.subst(x,p(str(X)))
    if not F:
        return False,[]
    return decode_pairs(m,L,forms,row,((X,Y) for Y in m.roots(F,y)))


def decode_pairs(m,L,forms,row,pairs):
    p,x,y,w = m.pari,m.x,m.y,m.w
    out, complete = [], True
    for X,Y in pairs:
        if not (X and Y and root(X)):
            continue
        l = Fraction(str(L.subst(x,p(str(X))).subst(y,p(str(Y)))))
        if not 0<l<1:
            continue
        u,v = root(l),root(1-l)
        if not u or not v:
            continue
        t = v/u
        V = Y*Y
        if X in (1,l) or V in (1,l,X) or X*V==l or X*X==l or V*V==l:
            continue
        H = p(0)
        for f in forms:
            H = p.gcd(H,f.subst(x,p(str(X))).subst(y,p(str(Y))))
        if not H:
            complete = False
            print("free last coordinate",key_name(row),X,Y,flush=True)
            continue
        for W in m.roots(H,w):
            output = verify(t,l,(X,V,W))
            if output and regular(output[0],row):
                out.append(output)
    return complete,out


def guarded_projection(m,P,L,forms,row):
    p,x,y,w = m.pari,m.x,m.y,m.w
    principal = p(1)
    exceptional = set()
    factors = p.factor(P)[0]
    for H in factors:
        if H.poldegree(x)==0:
            ys = m.roots(H,y)
            assert all(b in (-1,0,1) for b in ys)
            continue
        degrees = (int(H.poldegree(x)),int(H.poldegree(y)))
        # On these components the common third coordinate is W=1 or W=L.
        # A distinct common root forces the divided polynomials to vanish.
        if row==(560,586,612) and degrees in ((1,2),(2,4),(4,8)):
            guard = L if degrees==(4,8) else p(1)
            qq = []
            for f in forms:
                q,r = p.divrem(f,w-guard,w)
                assert r == f.subst(w,guard)
                assert not p.divrem(r,H,x)[1]
                qq.append(q)
            Q = p.polresultant(*qq,w)
            chart = p.polresultant(Q,H,x)
            assert chart
            ys = m.roots(chart,y)
            exceptional.update(ys)
            print("guarded factor",*degrees,"exceptional Y",sorted(map(str,ys)),flush=True)
        else:
            principal *= H
    return principal,exceptional


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height",type=int)
    parser.add_argument("--maxprime", type=int, default=97)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--y", action="store_true")
    parser.add_argument("--guarded-projection", action="store_true")
    parser.add_argument("--row")
    args = parser.parse_args()
    model = Models()
    rows = [row for row in target_rows() if row[0]==560 and row!=(560,569,576)]
    for row in rows[args.shard::args.shards]:
        if args.row and key_name(row) not in args.row.split(";"):
            continue
        P,L,forms = shape(model,row)
        degree = [int(P.poldegree(v)) for v in (model.x,model.y)]
        if args.y:
            sieve_P,exceptional = guarded_projection(model,P,L,forms,row) if args.guarded_projection else (P,set())
            if args.guarded_projection:
                degree = [int(sieve_P.poldegree(v)) for v in (model.x,model.y)]
            print("START",key_name(row),"degree",*degree,flush=True)
            count = unresolved = septuples = 0
            exceptional = {Y for Y in exceptional if max(abs(Y.numerator),Y.denominator)<=args.height}
            candidates = chain(exceptional,(Y for Y in survive_y(model,sieve_P,args.height,args.maxprime)
                                            if Y not in exceptional))
            for Y in candidates:
                if Y in (-1,0,1):
                    continue
                f = (P if Y in exceptional else sieve_P).subst(model.y,str(Y))
                if not f:
                    unresolved += 1
                    print("unresolved",key_name(row),Y,flush=True)
                    continue
                pairs = ((X,Y) for X in model.roots(f,model.x))
                complete, values = decode_pairs(model,L,forms,row,pairs)
                count += int(complete)
                unresolved += int(not complete)
                for vals, roots in values:
                    septuples += 1
                    print("SEPTUPLE",key_name(row),vals,roots,flush=True)
            print("ROW",key_name(row),"H(Y)",args.height,"degree",*degree,
                  "solved",count,"unresolved",unresolved,"septuples",septuples,flush=True)
            continue
        tables = list(residues(model,P,args.maxprime))
        print("START",key_name(row),"degree",*degree,
              "residues",[len(good) for _,good in tables],flush=True)
        solved = unresolved = septuples = 0
        for X in survive_x(isqrt(args.height),tables):
            complete,values = decode(model,P,L,forms,row,X)
            if complete:
                solved += 1
            else:
                unresolved += 1
                print("unresolved",key_name(row),X,flush=True)
            for values,witnesses in values:
                septuples += 1
                print("SEPTUPLE",key_name(row),values,witnesses,flush=True)
        print("ROW",key_name(row),"H(X)",args.height,"degree",*degree,"solved",solved,
              "unresolved",unresolved,"septuples",septuples,flush=True)


if __name__ == "__main__":
    main()
