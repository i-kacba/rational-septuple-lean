"""Check smoothness of the (2,2) branch before pulling it back to the two anchor conics."""
import json
from fractions import Fraction
from itertools import product
from atlas_busy import controls
from flint import fmpq as Q,fmpq_poly as P

def qform(a,b,c,f):
    S=a+b+c+f;M=a*b*c*f;E=a*b+(a+b)*(c+f)+c*f
    return (1-M)**2+S*S-4*(1+E+M)

def coeffs(a,b,c):
    h=qform(a,b,c,0);u=qform(a,b,c,1);v=qform(a,b,c,-1)
    return ((u+v)/2-h,(u-v)/2,h)

def main():
    x=P([0,1]);
    for k,i,_,xs in controls():
        if k!=52:continue
        a,b=[Q(str(t)) for t in xs[:2]];A,B,C=coeffs(a,b,x);D=B*B-4*A*C
        assert A.gcd(B).gcd(C).degree()==0 and any(g.degree()==2 for g in (A,B,C))
        grid=[-1/a,-1/b,None];hits=[];tangent=[]
        def at(g,z):return g[2] if z is None else g(z)
        for u in grid:
            aq,bq,cq=[at(g,u) for g in (A,B,C)]
            if bq*bq==4*aq*cq:tangent.append(str(u))
            for v in grid:
                if not (aq if v is None else aq*v*v+bq*v+cq):hits.append([str(u),str(v)])
        print(json.dumps(dict(id=i,degree=D.degree(),squarefree=D.gcd(D.derivative()).degree()==0,grid=hits,tangencies=tangent,quartic=str(D))),flush=True)

if __name__=='__main__':main()
