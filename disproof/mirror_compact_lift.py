"""Lift unique bidegree factors by CRT, checking the reconstructed divisor in the exact resultant."""
import json
import sys
from pathlib import Path
from math import lcm
from cypari2 import Pari
import flint
from mirror_unanchored_factors import ROOT, factors


def run(key, pairs):
    par=Pari();data=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
    ctx=flint.fmpz_mpoly_ctx.get(tuple(data['projection']))
    cache=Path(__file__).with_name('.mirror-cache');cache.mkdir(exist_ok=True)
    images={}; solved=set()
    for j in range(7):
        p=int(par.nextprime(2**30+1000*j))
        fs=factors(key,p); new={}
        for d in pairs:
            if d in solved:continue
            entries=[f for f,m in fs if f.degrees()==d]
            if len(entries)!=1:continue
            f=entries[0];new[d]={ij:int(c) for ij,c in f.terms()}
        for d,ones in new.items():
            residues,m=images.get(d,({},1));inv=pow(m,-1,p)
            for ij in residues.keys()|ones.keys():
                r=residues.get(ij,0);residues[ij]=r+m*(((ones.get(ij,0)-r)*inv)%p)
            m*=p;images[d]=(residues,m)
            prev=cache/('lift_'+key+'_'+str(d[0])+'x'+str(d[1])+'.txt')
            try: coeff={k:par.lift(par.bestappr(par.Mod(r,m))) for k,r in residues.items()}
            except Exception:continue
            den=lcm(*(int(a.denominator()) for a in coeff.values()))
            if den.bit_length()>60: continue
            candidate=ctx.from_dict({k:int(c*den) for k,c in coeff.items()})
            if prev.exists() and str(candidate)==prev.read_text():
                # Exact divisibility in Z[L,V] is independent of all CRT choices.
                l,x=map(par,data['projection']);y=par(data['middle_variable'])
                f,g=map(par,data['resultant_of'])
                par.allocatemem(128<<20,1024<<20,silent=True)
                raw=f.polresultant(g,y)
                # Dividing the primitive part has the same result for a
                # primitive factor of positive degree in both variables.
                raw=flint.fmpz_mpoly(str(raw),ctx)
                if not divmod(raw,candidate)[1]:
                    from mirror_genus import Projection
                    from mirror_scan import integral,toric_factors
                    solved.add(d);curve=par(str(candidate))
                    genus=Projection(par,curve,l,x).genus()
                    print(key,d,'exact divisor, normalization genus',genus,flush=True)
                    for prime in (7,11,13,17,19,23,29,31,37,41,43,47,53,59):
                        if not (integral(par,curve,l,x,prime) or integral(par,curve,x,l,prime)):continue
                        degrees=toric_factors(par,curve,l,x,prime)
                        if sum(degrees)==genus:
                            print(key,d,'ordinary',prime,degrees,flush=True)
                            if len(degrees)==1:break
            prev.write_text(str(candidate))
            print(key,d,'CRT modulus bits',m.bit_length(),'height bits',max(abs(int(a*den)).bit_length() for a in coeff.values()),flush=True)
        if solved==set(pairs):break

if __name__=='__main__':run(sys.argv[1],[tuple(map(int,a.split('x'))) for a in sys.argv[2:]])

