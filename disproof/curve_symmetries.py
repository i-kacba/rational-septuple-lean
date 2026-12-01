"""Check small independent fractional-linear symmetries of the H27 models."""
from itertools import product
from math import gcd
from pathlib import Path
import sympy as S

r,w=S.symbols("r w")
root=Path(__file__).resolve().parent.parent/"regconf"

def read(path):
    return S.Poly(S.sympify(path.read_text().replace("^","**"),locals={"h27t":r,"h27w":w,"r_product":r,"u_cross":w}),r,w)

def norm(*a):
    return gcd(*a)==1 and next((x for x in a if x),0)>0

def matrices(bound=2):
    return [m for m in product(range(-bound,bound+1),repeat=4) if norm(*m) and m[0]*m[3]!=m[1]*m[2]]

def eval_poly(pol,t,z,p):
    return sum(c*pow(t,i,p)*pow(z,j,p) for (i,j),c in pol)%p

def run():
    mats=matrices()
    prime=1009
    for f in sorted(root.glob("closure_H27_*.txt")):
        P=read(f)
        terms=[(tuple(ij),int(c)) for ij,c in P.terms()]
        ds=P.degree_list()
        samples=[(151,53),(124,37),(58,172),(20,31)]
        for swap in (False,True):
            if swap and ds[0]!=ds[1]:
                continue
            arrays=[]
            for t,z in samples:
                os=eval_poly(terms,t,z,prime)
                ts,ws=(z,t) if swap else (t,z)
                def arr(s,deg):
                    out=[]
                    for a,b,c,d in mats:
                        den=(c*s+d)%prime
                        x=(a*s+b)*pow(den,-1,prime)%prime if den else 0
                        out.append([pow(den,deg,prime)*pow(x,i,prime)%prime for i in range(deg+1)])
                    return out
                arr1,arr2=arr(ts,ds[0]),arr(ws,ds[1])
                B=[[sum(c*A[i] for (i,j),c in terms if j==k)%prime for k in range(ds[1]+1)] for A in arr1]
                arrays.append((B,arr2,pow(os,-1,prime)))
            def value(k,i,j):
                B,C,f=arrays[k]
                return sum(a*b for a,b in zip(B[i],C[j]))*f%prime
            hits=[]
            for i,j in product(range(len(mats)),repeat=2):
                a=value(0,i,j)
                if a and all(value(k,i,j)==a for k in range(1,len(samples))):
                    m,n=mats[i],mats[j]
                    h,k=(w,r) if swap else (r,w)
                    a,b,c,d=m;e,f0,g,h0=n
                    fnew=S.Poly(sum(c0*(a*h+b)**ii*(c*h+d)**(ds[0]-ii)*(e*k+f0)**jj*(g*k+h0)**(ds[1]-jj) for (ii,jj),c0 in terms),r,w)
                    if fnew.monic()==P.monic():
                        hits.append((m,n))
            print(f.name,swap,hits,flush=True)

if __name__=="__main__":
    run()
