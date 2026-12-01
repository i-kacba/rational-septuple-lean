"""Identify real projection components among the smaller swap factors."""

import argparse
from itertools import combinations
import json

from mirror_models import HERE,Models
from superpositions_genus import analyze,u,z,S


def chart_data(m,stem,pair):
    p = m.pari
    axis,ordinate = (m.x,m.v) if pair else (m.y,m.L)
    B = p.varlower("base")
    A = p.varhigher("ordinate")
    C = p.varhigher("last")
    data = json.loads((HERE/f"mirror_{stem}.json").read_text())
    ff = [p(f).substvec([axis,ordinate,m.w],[B,A,C]) for f in data["remaining"]]
    return B,A,C,ff


def inspect(m,stem,pair,include_large,guards_only):
    p = m.pari
    B,A,C,ff = chart_data(m,stem,pair)
    factors = json.loads((HERE/f"mirror_{stem}_factors.json").read_text())
    for poly,k,dx,dy in factors:
        if min(dx,dy)<2 or (min(dx,dy)>6 and not include_large):
            continue
        axis,ordinate = (m.x,m.v) if pair else (m.y,m.L)
        h = p(poly).substvec([axis,ordinate],[B,A])
        forms = [p.Pol([p.Mod(f.polcoef(i,C),h)
                        for i in range(f.poldegree(C),-1,-1)],C) for f in ff]
        G = p.gcd(*forms)
        print(stem,dx,dy,"last degrees",[int(f.poldegree(C)) for f in forms],
              "gcd degree",G.poldegree(C),flush=True)
        if G.poldegree(C)==1:
            W = -G.polcoef(0,C)/G.polcoef(1,C)
            b,a = (p.Mod(v,h) for v in (B,A))
            if pair:
                L = b*b
                V = a
                M = 2-(1+b)/(1-b)*(2-V-L/V)
            else:
                V = b*b
                L = a
                M = 1+2*b-b*b
            print("last representative zero",W==0,flush=True)
            if W and V:
                A0,A1 = 2-M,2-V-L/V
                checks = {
                    "W=1": W==1, "W=L": W==L,
                    "W=V": W==V, "W=L/V": W==L/V, "W^2=L": W*W==L,
                    "zero/colliding V": V in (1,L) or V*V==L,
                    "zero/colliding U": M in (1+L,V+L/V,W+L/W) or M*M==4*L,
                    "zero pair radicand": not (A0*A1*(2-W-L/W)),
                }
                print("guards",checks,flush=True)
                if not any(checks.values()):
                    D = L*(1-L)
                    other = (1-L,V-L,L/V-L,W-L,L/W-L)
                    print("cross-edge zero guards",
                          any(D+a*b==0 for a,b in combinations(other,2)),
                          any((D-L*a)**2 + (D-L*a)*a*M + a*a*L==0 for a in other),
                          flush=True)
        if guards_only:
            continue
        f = S.sympify(poly.replace("^","**"))
        ax,ord_ = map(S.Symbol,(str(axis),str(ordinate)))
        projected = f.subs({ax:u,ord_:z})
        try:
            analyze(projected)
        except (ValueError, AssertionError, ArithmeticError) as exc:
            print("ramification incomplete",type(exc).__name__,str(exc)[:240],flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--large",action="store_true")
    ap.add_argument("--guards-only",action="store_true")
    ap.add_argument("--model")
    args = ap.parse_args()
    model = Models()
    for stem,pair in (("580_596_612_paired",True),("580_596_613_paired",True),
                      ("560_610_613_swap",False)):
        if args.model is None or args.model==stem:
            inspect(model,stem,pair,args.large,args.guards_only)
