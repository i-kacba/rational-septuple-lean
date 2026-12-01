"""Search quadratic rational-coordinate pencils through zero-entry sextuples; genus of the affine spoke pencil."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import isqrt
from pathlib import Path
import json
from collections import Counter
def root(x):
    if x<0:return None
    n,d=isqrt(x.numerator),isqrt(x.denominator);return Q(n,d) if n*n==x.numerator and d*d==x.denominator else None
def sums(x,y):
    r=root(1+x*y);assert r is not None and r!=1
    # Choose R(0)=+r or -r after fixing the sign at infinity.
    return [(x+y)/(4*(lam-1)) for u in (r,-r) for lam in [2/(1+u)]]
def product_ok(x,y,a,b,ss):
    assert a and b
    return any(a+b==v and (a+x/4)*(b+y/4)==2*a*b/(1+u) for u,v in zip((root(1+x*y),-root(1+x*y)),ss))
def pencil(xs):
    edges=list(combinations(range(6),2));options={ij:sums(xs[ij[0]],xs[ij[1]]) for ij in edges};quads=0;candidate=Counter()
    for i,j,k,l in combinations(range(6),4):
        for s,t,u in product(options[i,j],options[i,k],options[j,k]):
            a=(s+t-u)/2;b=s-a;c=t-a
            if not a or not b or not c:continue
            for v in options[i,l]:
                d=v-a
                if not d or b+d not in options[j,l] or c+d not in options[k,l]:continue
                candidate['linear']+=1;L=[i,j,k,l];D=[a,b,c,d]
                if all(product_ok(xs[L[m]],xs[L[n]],D[m],D[n],options[L[m],L[n]]) for m,n in combinations(range(4),2)):
                    candidate['quadratic']+=1
        quads+=1
    return quads,candidate
def affine(xs):
    bits={};rows=[];branch=0
    for x,y in combinations(xs,2):
        # Coefficients after normalizing the quadratic to be monic.
        B=4*(x+y)/(x*y);C=16*(1+x*y)/(x*x*y*y);q=root(B*B-4*C)
        if q==0:continue
        fs=[('point',(-B-q)/2),('point',(-B+q)/2)] if q is not None else [('quad',B,C)]
        row=0
        for f in fs:
            if f not in bits:bits[f]=len(bits);branch+=1 if f[0]=='point' else 2
            row^=1<<bits[f]
        rows.append(row)
    piv={}
    for m in rows:
        while m:
            b=m.bit_length()-1
            if b not in piv:piv[b]=m;break
            m^=piv[b]
    r=len(piv);return r,branch,1+(1<<(r-2))*(branch-4)
def main():
    raw=json.loads(Path('../boundary_seeds.json').read_text());sets=sorted({tuple(sorted(map(Q,row['S']))) for row in raw});hist=Counter();tot=Counter();data=[]
    for xs in sets:
        q,stats=pencil(xs);tot.update(stats);tot['quadruples']+=q;geom=affine(xs);hist[geom]+=1;data.append(dict(entries=list(map(str,xs)),affine=geom,quadratic_subset_candidates=dict(stats)))
    print('sextuples',len(sets),'quadratic pencils',tot,'affine genera',hist);Path('exceptional_boundary_pencils.json').write_text(json.dumps(data))
if __name__=='__main__':main()
