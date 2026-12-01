"""Genus-six cyclic quotient, and a sieve on its degree-five sum projection."""

import argparse
from fractions import Fraction
import subprocess

from sympy import primerange
from mirror_cycle_search import F
from mirror_models import HERE,REFL,Models,regular,root,verify


def quotient_model(m):
    p = m.pari
    y,x,L,S = (p(n) for n in ("w","v","u","L"))
    z = S-x-y
    a,b = F(x,y)-F(y,z),F(y,z)-F(z,x)
    resultant = m.strip(p.polresultant(a,b,y),3*x-S)
    assert resultant.poldegree(x)==15
    witness = []
    for s in range(-18,20):
        r = resultant.subst(S,s)
        if r.poldegree(x)!=15 or p.gcd(r,r.deriv(x)).poldegree(x)>0:
            continue
        try:
            aa,bb = (p.Mod(1,r)*f.subst(S,s) for f in (a,b))
            g = p.gcd(aa,bb)
            if g.poldegree(y)!=1:
                continue
            yy = -g.polcoef(0,y)/g.polcoef(1,y)
            l = F(p.Mod(x,r),yy)
            characteristic = p.charpoly(l,L)
        except ArithmeticError:
            continue
        q = characteristic/p.gcd(characteristic,characteristic.deriv(L))
        q /= q.pollead(L)
        if q.poldegree(L)!=5 or q**3!=characteristic:
            continue
        witness.append((s,q))
        if len(witness)==23:
            break
    assert len(witness)==23
    # S=x+y+z has a simple pole at every pole of L and L has order at
    # most four there. The coefficient of L^(5-k) has degree at most 4k.
    coefficients = []
    for k in range(1,6):
        coef,factor = p(0),p(1)
        for s,q in witness[:4*k+1]:
            coef += (q.polcoef(5-k,L)-coef.subst(S,s))/factor.subst(S,s)*factor
            factor *= S-s
        coefficients.append(coef)
    Q = L**5+sum(coef*L**(4-k) for k,coef in enumerate(coefficients))
    for s,q in witness:
        assert Q.subst(S,s)==q
    print("characteristic-polynomial samples", [s for s,q in witness],flush=True)
    return Q,resultant


def tables(m,P,maxprime):
    p,x,y = m.pari,m.x,m.y
    for q in primerange(3,maxprime+1):
        pp = P*p.Mod(1,q)
        roots = {}
        for i in range(q):
            roots.setdefault(i*i%q,[]).append(i)
        allowed = [0]*(q+1)
        for a in range(q):
            for b0 in p.polrootsmod(pp.subst(x,a),q):
                b = int(b0.lift())
                L = F(a,b)%q
                if L not in roots or (1-L)%q not in roots:
                    continue
                if b:
                    d = (2-b*b-L*pow(b*b,-1,q))%q
                    cc = [(1+i)%q for i in roots.get(d,())]
                else:
                    cc = range(q) if not L else ()
                for c in cc:
                    if (F(c,a)-L)%q==0:
                        allowed[(a+b+c)%q] = 1
        # At a prime 1 mod 4, cancellation cannot hide a pole of x,y,z
        # in a finite residue of S: the leading-form resultant is -3^7.
        allowed[q] = int(q%4==1)
        yield q,''.join(map(str,allowed))


def decode(m,R,S):
    p,y,x,s = m.pari,m.w,m.v,m.L
    S0 = p(str(S))
    X = R.subst(s,S0)
    if not X:
        raise ValueError(f"zero fibre at S={S}")
    for a in set(m.roots(X,x)) | {S/3}:
        u = p(str(a))
        z = S0-u-y
        g = p.gcd(F(u,y)-F(y,z),F(y,z)-F(z,u))
        if not g:
            raise ValueError(f"undetermined y at S={S}, x={a}")
        for b in m.roots(g,y):
            c = S-a-b
            L = F(a,b)
            if not (L==F(b,c)==F(c,a) and 0<L<1):
                continue
            r,sr = root(L),root(1-L)
            if not r or not sr:
                continue
            out = verify(sr/r,L,(a*a,b*b,c*c))
            if out and regular(out[0],(560,569,576)):
                yield out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height",type=int)
    parser.add_argument("--maxprime", type=int, default=197)
    args = parser.parse_args()
    m = Models()
    Q,R = quotient_model(m)
    quotient = str(Q).replace("L","S").replace("u","L")
    lift = str(R).replace("L","S").replace("v","x")
    (HERE/"mirror_cycle_quotient.txt").write_text(
        f"Quotient Q(S,L) = 0\n{quotient}\n\nLift R(S,x) = 0\n{lift}\n"
    )
    print("model degrees",Q.poldegree(m.u),Q.poldegree(m.L),
          "lift",R.poldegree(m.v),flush=True)
    P = m.pari((REFL/"exceptional_cycle_plane.txt").read_text().replace("**","^"))
    residues = HERE/"mirror_cycle_sum_residues.txt"
    with residues.open("w") as out:
        for p,row in tables(m,P,args.maxprime):
            print(p,row,file=out)
            print("prime",p,"allowed",row.count("1"),flush=True)
    with subprocess.Popen([HERE/"projection_sieve",str(args.height),str(args.height),residues],
                          text=True,stdout=subprocess.PIPE) as run:
        candidates = hits = 0
        for line in run.stdout:
            s = Fraction(*map(int,line.split()))
            if not -Fraction(3,2) < s < Fraction(9,2):
                continue
            candidates += 1
            for values, roots in decode(m,R,s):
                hits += 1
                print("SEPTUPLE",values,roots,flush=True)
        if run.wait():
            raise RuntimeError(f"Sieve exited with code {run.returncode}")
    print("complete",args.height,"exact fibres",candidates,"septuples",hits)


if __name__ == "__main__":
    main()
