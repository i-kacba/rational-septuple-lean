"""Mixed-valuation infinity charts for the last two local-status rows."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations,product
from math import gcd,isqrt,prod
from pathlib import Path
import json
import numpy as np
from cypari2 import Pari
from four_tropical import R,t,Z,newton,reconstruct,qvalue,invmod
from four_dyadic_model import equations,systems,terms

par=Pari();S=par("t"); keys=["0,564,601,606","0,565,586,606"]

def partitions(B):
    if not B:yield ();return
    a,*others=B
    for v in partitions(others):
        yield ((a,),*v)
        for i in range(len(v)):
            yield (*v[:i],(a,*v[i]),*v[i+1:])

@lru_cache(maxsize=256)
def polynomials(eq,w,comp):
    C=dict(comp);primary=min(C.values());pows=[]
    for i,wi in enumerate(w):
        if i not in C:z=t**(wi+1)*Z[i]
        else:
            a=1 if C[i]==primary else Z[C[i]]
            z=a+(0 if i==C[i] else t*Z[i])
        pows.append([1,z,z*z])
    src=terms(eq);total=max(sum(m) for m,c in src)
    poly=sum(c*t**(total-sum(m))*prod(pows[i][e] for i,e in enumerate(m) if e) for m,c in src)
    poly=poly//t**int(poly.term_content().degrees()[0])
    return poly

def leading(f):
    return [(tuple(map(int,m[1:])),int(c)) for m,c in f.to_dict().items() if not m[0]]

def candidates(F,cols,p):
    # Filter each equation before expanding the next into values on the residue grid.
    ls=sorted(map(leading,F),key=len)
    if any(len(z)==1 for z in ls): # a monomial may vanish at an offset; retain those possibilities
        pass
    x=np.indices((p,)*6,dtype=np.int64).reshape(6,-1)
    col={j:i for i,j in enumerate(cols)}
    for poly in ls:
        out=np.zeros(x.shape[1],dtype=np.int64)
        for ex,c in poly:
            v=c%p
            for j,e in enumerate(ex):
                if e and j in col:v=(v*np.power(x[col[j]],e))%p
            out+=v
        x=x[:,out%p==0]
        if not x.shape[1]:return
    for a in x.T:
        z=[1]*7
        for j,b in zip(cols,a):z[j]=int(b)
        yield z

def mat_series(F,v,cols,L):
    q=[par(z.numerator)/z.denominator for z in v]
    coeff=[[(int(m[0]),tuple(map(int,m[1:])),int(c)) for m,c in f.to_dict().items()] for f in F]
    def at(f,x):
        return sum(c*S**d*prod(z**m for z,m in zip(x,ex) if m) for d,ex,c in f if d<=L)
    J=[[qvalue(f.derivative("z"+str(i)),v) for i in cols] for f in F]
    I=par.matrix(6,6,[par(z.numerator)/z.denominator for row in J for z in row])**(-1)
    err=par(f"O(t^{L+1})");q=[z+err for z in q]
    for j in range(1,L+1):
        a=I*par.Col([at(f,q).polcoef(j,S) for f in coeff])
        for i,b in zip(cols,a):q[i]-=b*S**j
    return q

def classify(w,comp,z,src):
    C=dict(comp);primary=min(C.values());cols=[i for i in range(7) if i!=primary]
    a=mat_series(src,z,cols,6)
    x=[S**w[i]*a[i] if i not in C else
       (1 if C[i]==primary else a[C[i]])/S+(0 if C[i]==i else a[i]) for i in range(7)]
    if not all(x) or any(b==c for b,c in combinations(x,2)):return
    out=[]
    for b,c in combinations(x,2):
        rad=1+b*c
        if not rad:return
        d=int(rad.valuation(S));unit=rad.polcoef(d,S)
        out.append([d,str(unit)])
    for i in (0,):  # both rows have the same Piezas board
        if prod(x[j] for j in (3,4,5,6))==1:return
    even=[];odd=[]
    for d,unit in out:
        a=Fraction(unit)
        (odd if d%2 else even).append(a)
    twist=odd[0] if odd else Fraction(1)
    restrictions=sorted(set(int(par(a.numerator*a.denominator).core()) for a in [*even,*(a*twist for a in odd)])-{1})
    return dict(edges=out,twist=str(twist),square_classes=restrictions)

def main():
    import sys
    p=int(sys.argv[1]) if len(sys.argv)>1 else 5
    wider=bool(sys.argv[2:])
    for key in keys:
        dest=Path("four_weighted_"+key+".json")
        out=json.loads(dest.read_text()) if dest.exists() else {}
        if "Q" in out:continue
        row=tuple(map(int,key.split(",")));eq=systems(row)
        w0=([-1 if i in (1,3,6) else 0 if i==0 else 2 if i==2 else 1 for i in range(7)]
            if key==keys[0] else [-1 if i in (1,2,3) else 0 if i==4 else 1 for i in range(7)])
        def weights():
            yield tuple(w0)
            for B in combinations(range(7),3):
                if set(B)!={i for i,a in enumerate(w0) if a==-1} and not wider:continue
                small=sorted(set(range(7))-set(B))
                for u in small:
                    for high in (None,*[a for a in small if a!=u]):
                        yield tuple(-1 if i in B else 0 if i==u else 2 if i==high else 1 for i in range(7))
        seen=set();count=0
        for w in dict.fromkeys(weights()):
            if "Q" in out:break
            B=tuple(i for i,wi in enumerate(w) if wi==-1);primary=min(B);cols=[i for i in range(7) if i!=primary]
            for part in partitions(B):
                if "Q" in out:break
                comp=tuple(sorted((i,min(c)) for c in part for i in c));C=dict(comp)
                for mode,sy in reversed(list(zip(("original","vieta"),eq))):
                    if "Q" in out:break
                    F=[polynomials(e,w,comp) for e in sy]
                    G=[[f.derivative("z"+str(i)) for i in cols] for f in F]
                    for v in candidates(F,cols,p):
                        if any(v[i]==0 for i in range(7) if i not in C or C[i]==i):continue
                        if invmod([[g(0,*v) for g in rr] for rr in G],p,p) is None:continue
                        n=28 if p<7 else 20
                        y=newton(F,G,cols,v,p,n,0)
                        q=[reconstruct(z,p**n) for z in y]
                        if any(z is None for z in q) or any(qvalue(f,q) for f in F):continue
                        ident=(w,comp,tuple(q))
                        if ident in seen:continue
                        seen.add(ident);count+=1
                        ans=classify(w,comp,q,F)
                        if not ans:continue
                        field=",".join(map(str,ans["square_classes"])) or "Q"
                        if field in out:continue
                        out[field]=dict(w=w,comp=comp,v=list(map(str,q)),system=mode,**ans)
                        dest.write_text(json.dumps(out,indent=1))
                        print(key,field,w,flush=True)
                        if field=="Q":break
        print("weight scan",key,p,wider,"rational initial points",count,"fields",list(out),flush=True)

if __name__=="__main__":main()
