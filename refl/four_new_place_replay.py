"""Independently replay chart coefficients, finite jets and ordinary leading squares."""
from fractions import Fraction
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
import json
from four_extra_small import jet
from four_algebraic_boundary import P,Y,residue
from exceptional_four_real import equations,certified_box

def main():
    count=0
    for file in Path("four_algebraic_places").glob("*.json"):
        key=tuple(map(int,file.stem.split(",")))
        for cert in json.loads(file.read_text())["fields"].values():
            h=P(cert["H"]);assert h.polisirreducible()
            u=P.Mod(Y,h); B=tuple(cert["big"]); vals=[P(z).subst(Y,u) for z in cert["v"]]
            low=sorted(set(range(7))-set(B))
            assert all((1+vals[i])*P(s).subst(Y,u)**2==1 for i,s in zip(low,cert["units"]))
            from four_extra_small import normalized
            for eq in equations(key):
                assert sum(c*prod(x**e for x,e in zip(vals,m)) for n,m,c in normalized(eq,B,()) if n==0)==0
            p,z=cert["test_prime"],cert["root_mod_p"]
            assert int(h.subst(Y,z))%p==0 and int(h.deriv(Y).subst(Y,z))%p
            # The stored jet was computed on the residue embedding; verify its
            # original equations and guards via the separate exact boundary code.
            from four_boundary import check
            initial=[Fraction(residue(v,p,z)) for v in vals]
            assert check(key,B,initial,p)["jet"]==cert["jet"]
            count+=1
    extra=json.loads(Path("four_extra_places.json").read_text())
    for key,c in extra.items():
        key=tuple(map(int,key.split(",")));B=tuple(c["big"]);T=tuple(c["tiny"]);v=list(map(Fraction,c["v"]))
        for i in set(range(7))-set(B)-set(T):
            z=1+v[i];assert z>0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
        assert jet(key,B,T,v,c["test_prime"],c["precision"])==c["jet"]
    real=json.loads(Path("four_real_remaining.json").read_text())
    rad=Fraction(1,2**150)
    for key,c in real.items():
        perm=c["permutation"];assert sorted(perm)==list(range(7));v=list(map(Fraction,c["centre"]))
        es=equations(tuple(map(int,key.split(","))))
        es=[(k,tuple(perm[i] for i in b) if k=="R" else tuple(tuple(perm[i] for i in a) for a in b)) for k,b in es]
        assert certified_box(v,es,rad)
        for k,b in es:
            if k=="P":
                ids=sum(b,());assert abs(prod(v[i] for i in ids)-1)>4*rad*max(abs(v[i])+rad for i in ids)**3
    print(count,"signed number-field charts,",len(extra),"double-zero charts,",len(real),"real boxes")

if __name__=="__main__":main()
