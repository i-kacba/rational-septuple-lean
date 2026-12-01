"""Necessary projective r classes modulo small prime powers on each plane factor.

A child box uses its translated primitive equation. It can be rejected only when
the new constant term is a nonzero residue or a required square fails modulo
the box modulus. Stopping at finite depth gives a superset of every local image.
"""
import json
from pathlib import Path
from flint import fmpz_mpoly_ctx
from four_height import EXCLUDED, load_rows, tag
from functools import lru_cache

R = fmpz_mpoly_ctx.get(("k","r"))
K,T = R.gens()

@lru_cache(None)
def squares(mod):
    return {i*i % mod for i in range(mod)}

def masks(source, p, depth):
    F = R.from_dict({ij:int(c) for ij,c in source.to_dict().items()})
    dk,dr=map(int,F.degrees())
    limit=p**depth
    allowed=[set(),set()]
    for rp in (0,1):
        for kp in (0,1):
            poly=R.from_dict({(dk-i if kp else i,dr-j if rp else j):c for (i,j),c in F.to_dict().items()})
            def visit(eq, k0,r0,step):
                nxt=step*p
                for j in range(p if step>1 or not rp else 1):
                    r=r0+j*step
                    if all(z in allowed[rp] for z in range(r,limit,nxt)):
                        continue
                    m,n=(1,r) if rp else (r,1)
                    for i in range(p if step>1 or not kp else 1):
                        if int(eq(i,j))%p:
                            continue
                        k=k0+i*step
                        a,b=(1,k) if kp else (k,1)
                        if (b*(n*n*b+(m*m-n*n)*a))%nxt not in squares(nxt) or (a*((m-n)**2*a+b*n*(2*m-n)))%nxt not in squares(nxt):
                            continue
                        if nxt==limit:
                            allowed[rp].add(r)
                            break
                        # If the ordinate is smooth at this stage, every r in the
                        # residue class lifts on the plane. Keeping all of them is
                        # conservative even if a later square test would fail.
                        if int(eq.derivative("k")(i,j))%p:
                            allowed[rp].update(range(r,limit,nxt))
                            break
                        child=eq.compose(p*K+i,p*T+j).primitive()[1]
                        visit(child,k,r,nxt)
            visit(poly,0,0,1)
    return dict(p=p,mod=limit,finite=sorted(allowed[0]),inverse=sorted(allowed[1]))

def main():
    from four_height import R as QR,fmpq_mpoly
    import sys
    configs=[(2,7),(3,4),(5,2),(7,2)]
    dst=Path("four_prime_power");dst.mkdir(exist_ok=True)
    forms={s for info in load_rows().values() for d,s in info["factors"] if s not in EXCLUDED}
    for s in sorted(forms,key=len):
        key=tag(s)
        if sys.argv[1:] and key not in sys.argv[1:]:
            continue
        dest=dst/(key+".json")
        if dest.exists():
            continue
        f=fmpq_mpoly(s,QR)
        data=[masks(f,p,d) for p,d in configs]
        dest.write_text(json.dumps(data))
        print(key,[(a["mod"],len(a["finite"])+len(a["inverse"])) for a in data],flush=True)

if __name__=="__main__":
    main()
