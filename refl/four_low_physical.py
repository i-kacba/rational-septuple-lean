"""Check which generic h-lifts of undominated eliminants lie on coordinate guards."""
from pathlib import Path
import json,sys
from itertools import combinations
from four_height import load_rows,tag,R
from four_piezas_plane import make_chart,make
from flint import fmpq_mpoly_ctx,fmpq_mpoly

Q=fmpq_mpoly_ctx.get(("k","r"))

def coeffs(p):
    dic=p.to_dict()
    return [Q.from_dict({(j,k):z for (d,j,k),z in dic.items() if i==d}) for i in range(int(p.degrees()[0])+1)]
def guard_basis(X,D,n,d):
    guards=[("scale",D)]
    if d is not None:guards.extend([("spare denominator",d),("spare zero",n)])
    guards += [(f"entry {i} zero",a) for i,a in enumerate(X[1:7],1)]
    guards += [(f"entries {i},{j} equal",X[i]-X[j]) for i,j in combinations(range(1,7),2)]
    guards += [(f"zero edge {i},{j}",D+X[i]*X[j]) for i,j in combinations(range(1,7),2)]
    if d is not None:
        guards += [(f"spare equals {i}",n-d*X[i]) for i in range(1,7)]
        guards += [(f"zero edge 0,{i}",D*d+n*X[i]) for i in range(1,7)]
    return guards

def generic_pair(F,a,b,guards,centres=range(2,32)):
    ca,cb=coeffs(a),coeffs(b)
    from cypari2 import Pari
    P=Pari();P.allocatemem(48*1024**2,384*1024**2,silent=True);x=P("x");y=P("y")
    samples=[]
    for r0 in centres:
        factors=F.subs({"r":r0}).factor()[1]
        if sum(f.degrees()[0]*e for f,e in factors)!=F.degrees()[0]:continue
        plain=[f for f,e in factors if e==1]
        if not plain:continue
        # Reduction at any simple closed place with leading coefficients units
        # bounds the generic gcd degree over the curve's function field.
        F0=min(plain,key=lambda f:f.degrees()[0])
        def specialize(z):return [f.subs({"r":r0}) for f in z]
        at,bt=specialize(ca),specialize(cb)
        if not at[-1]%F0 or not bt[-1]%F0:continue
        field=P(str(F0).replace("k","y"))
        def at_poly(cs):
            return sum(P.Mod(P(str(z).replace("k","y")),field)*x**j for j,z in enumerate(cs))
        g=P.gcd(at_poly(at),at_poly(bt));degree=int(g.poldegree(x))
        samples.append((degree,r0,F0,g))
        if degree<=1 or len(samples)==3:break
    if not samples:return dict(sample=None,guard=[],reason="no suitable specialization")
    degree,r0,F0,g=min(samples,key=lambda w:w[0])
    field=P(str(F0).replace("k","y"))
    if not degree:return None
    causes=[]
    for label,h in guards:
        z=P.gcd(g,at_poly(specialize(coeffs(h))))
        if z.poldegree(x)>0:causes.append((len(coeffs(h)),label,h))
    P("z")
    field=P(str(F).replace("k","y").replace("r","z"))
    field=field/field.pollead(y)
    def lift_poly(cs):
        return sum(P.Mod(P(str(t).replace("k","y").replace("r","z")),field)*x**j for j,t in enumerate(cs))

    cert=[]
    for _,label,h in sorted(causes,key=lambda item:(item[1] not in ("spare denominator","entries 2,5 equal"),item[0])):
        v=lift_poly(coeffs(h))**degree
        if not v:
            cert.append(label);break
        v=v/v.pollead(x)
        for side in sorted((ca,cb),key=lambda cs:(len(cs),sum(len(f.to_dict()) for f in cs))):
            side=lift_poly(side)
            rest=side%v
            if not rest:continue
            rest=rest/rest.pollead(x)
            while rest:
                v,rest=rest,v%rest
                if rest:rest=rest/rest.pollead(x)
            if int(v.poldegree(x))<degree:break
        if int(v.poldegree(x))==degree:
            cert.append(label);break

    return dict(sample=r0,sample_factor=str(F0),sample_gcd_degree=degree,guard=cert)

def factor_proof(F,fs,guards,pairs=None):
    if pairs is None:
        return [p for a in fs[0] for b in fs[1] if (p:=generic_pair(F,a,b,guards)) is not None]
    # The complete factored resultants identify exactly which pairs contain F.
    # Start away from r=2, where several different components can have common roots.
    centres=(*range(3,32),2)
    return [p for i,j,_ in pairs if (p:=generic_pair(F,fs[0][i],fs[1][j],guards,centres)) is not None]

def main():
    _,X,D=make_chart();out={}
    keys={"6f89a274c2c3a59e","9db593c7866e869c","509edd797d784c06"}
    extra="--remaining" in sys.argv
    dest=Path("four_other_physical.json" if extra else "four_low_physical.json")
    branch=json.load(open("four_branch.json"))
    for row,data in load_rows().items():
        targets={tag(s):s for d,s in data["factors"] if tag(s) in keys}
        if extra:
            from four_height import EXCLUDED
            targets={tag(s):s for _,s in data["factors"] if s not in EXCLUDED and tag(s) not in keys|{"59882c3d5bd2bf63"}|set(branch[row])}
        if not targets:continue
        choice,n,d,fs=make(tuple(map(int,row.split(","))),X,D)
        guards=guard_basis(X,D,n,d)
        out[row]={}
        for key,s in targets.items():
            answer=factor_proof(fmpq_mpoly(s,Q),fs,guards)
            out[row][key]=answer
            print(row,key,answer,flush=True)
            dest.write_text(json.dumps(out,indent=1))

if __name__=="__main__":main()
