"""Sieve the signed, degree-15 projection of the mirror three-cycle."""

import argparse
from fractions import Fraction
import subprocess

from sympy import primerange
from mirror_models import HERE, REFL, Models, regular, root, verify


def F(a,b):
    return a*a*(1+2*b-b*b-a*a)


def primes_table(model, P, maxprime):
    par,x,y = model.pari,model.x,model.y
    dy = int(P.poldegree(y))
    assert dy == 15 and P.polcoef(dy,y) in (-1, 1)
    for p in primerange(3, maxprime+1):
        pp = P*par.Mod(1,p)
        roots = {}
        for i in range(p):
            roots.setdefault(i*i % p,[]).append(i)
        status = []
        for a in range(p):
            allowed = False
            for root_b in par.polrootsmod(pp.subst(x,a),p):
                b = int(root_b.lift())
                L = F(a,b)%p
                if L not in roots or (1-L)%p not in roots:
                    continue
                if b:
                    d = (2-b*b-L*pow(b*b,-1,p)) % p
                    if any((F(1+z,a)-L)%p==0 for z in roots.get(d,())):
                        allowed = True
                        break
                elif not L:
                    allowed = True
                    break
            status.append(str(int(allowed)))
        # A pole of L violates the two square conditions for p = 3 mod 4.
        # If x or y has a pole then F(x,y) or F(y,z) has a pole there.
        status.append(str(int(p%4 == 1)))
        yield p,''.join(status)


def decode(model,P,a):
    y = model.y
    for b in model.roots(P.subst(model.x,str(a)),y):
        if not a or not b:
            continue
        L = F(a,b)
        if not 0 < L < 1:
            continue
        Lroot, one_root = root(L),root(1-L)
        if not Lroot or not one_root:
            continue
        t = one_root/Lroot
        zroot = root(2-b*b-L/(b*b))
        if zroot is None:
            continue
        for c in set((1+zroot,1-zroot)):
            if F(c,a) != L:
                continue
            output = verify(t,L,(a*a,b*b,c*c))
            if output and regular(output[0],(560,569,576)):
                yield output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height",type=int)
    parser.add_argument("--maxprime",type=int,default=197)
    args = parser.parse_args()
    model = Models()
    P = model.pari((REFL/"exceptional_cycle_plane.txt").read_text().replace("**","^"))
    residues = HERE/"mirror_cycle_residues.txt"
    with residues.open("w") as out:
        for p,row in primes_table(model,P,args.maxprime):
            print(p,row,file=out)
            print("prime",p,"allowed",row.count("1"),flush=True)
    with subprocess.Popen([HERE/"projection_sieve",str(args.height),str(args.height),residues],
                          text=True,stdout=subprocess.PIPE) as run:
        candidates = hits = 0
        for line in run.stdout:
            a = Fraction(*map(int,line.split()))
            if not -Fraction(1,2) < a < Fraction(3,2):
                # F(z,a)>0 implies a>1-sqrt(2), and F(a,b)>0 implies |a|<sqrt(2).
                continue
            candidates += 1
            for values, roots in decode(model,P,a):
                hits += 1
                print("SEPTUPLE",values,roots,flush=True)
        if run.wait():
            raise RuntimeError(f"Sieve exited with code {run.returncode}")
    print("complete",args.height,"exact fibres",candidates,"septuples",hits)


if __name__ == "__main__":
    main()
