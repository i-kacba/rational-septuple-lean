"""Symmetric DKMS chart for row 315,567,590,606, with the two exterior siblings unordered."""
from functools import lru_cache
from pathlib import Path
import json
from flint import fmpq_mpoly_ctx,fmpq_mpoly
from four_piezas_plane import ABC
from four_factored_resultant import factored_resultant
from four_height import tag

ROW="315,567,590,606"
DIR=Path("four_low_batch")/ROW
def elementary(coeffs,values):
    for x in values:coeffs=[a+x*b for a,b in zip(coeffs+[0],[0]+coeffs)]
    return coeffs
def primitive(coeff,guards):
    g=coeff[0]
    for v in coeff[1:]:g=g.gcd(v)
    for f,m in g.factor()[1]:
        if any(not z%f for z in guards):
            coeff=[v//(f**m) for v in coeff]
    return coeff
@lru_cache(None)
def system():
    ctx=fmpq_mpoly_ctx.get(("d","U","r"));d,U,r=ctx.gens()
    B=(r+1)**2;p=r*r*U-1;q=U-1;z=r*r*U-B
    a,b,c=p*q*B,p*z,q*z;D=p*q*z*B
    # In scale sqrt(D) the exterior entries are d,e,f. The two
    # remaining exterior entries solve the regular fifth quadratic.
    X=[0,d,0,0,a,b,c,0]
    L,M,N=ABC((0,1,4,5,6),X,D)
    guards=[r,r-1,r+1,U,D,d,d-a,d-b,d-c,a-b,a-c,b-c,
            D+d*a,D+d*b,D+d*c,L]
    L,M,N=primitive([L,M,N],guards)
    sibling=[L,-M,N]
    e0,e1,e2,e3,e4=elementary(sibling,[a,b])
    reg4=D*e1**2-4*e0*(D*D*e0+D*e2+e4)
    t0,t1,t2,t3,t4=elementary(sibling,[a,c])
    h,j=D*D*t0-t4,D*D*t1
    V=primitive([h*h,2*h*j-4*D**3*t0*(D*t1+t3),
                 j*j-4*D**3*t0*(D*D*t0+D*t2+t4)],guards)
    W=primitive(list(ABC((0,1,4,5,7),X,D)),guards)
    v,w,x=V;A,C,E=W
    both=(v*E-x*A)**2-(v*C-w*A)*(w*E-x*C)
    # Factoring the two univariate-in-d conditions preserves all nonguard components.
    Fs=[]
    for condition in (reg4,both):
        sides=[f for f,n in condition.factor()[1] if all(g%f for g in guards)]
        Fs.append(sides)
        print("source factors",[(f.degrees(),len(f.to_dict())) for f in sides],flush=True)
    return ctx,D,(d,a,b,c),(L,M,N),V,W,Fs
def build():
    dest=DIR/"dkms_model.json"
    if dest.exists():return json.loads(dest.read_text())
    *_,Fs=system();forms={};pairs={}
    for i,a in enumerate(Fs[0]):
        for j,b in enumerate(Fs[1]):
            print("projecting",i,j,flush=True)
            fac=factored_resultant(a,b,"d");assert fac is not None
            for f,m in fac:
                k=tag(str(f));forms[k]=str(f);pairs.setdefault(k,[]).append([i,j,m])
    model=dict(row=ROW,chart="dkms-symmetric",variables=["U","r"],forms=forms,pairs=pairs,systems=[[str(f) for f in z] for z in Fs])
    dest.write_text(json.dumps(model))
    print("plane",[(k,len(v)) for k,v in forms.items()],flush=True)
    return model
if __name__=="__main__":build()
