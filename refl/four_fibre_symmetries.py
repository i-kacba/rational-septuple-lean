"""Bound rational automorphisms preserving the r-pencil, including nontrivial base action."""
import json
from fractions import Fraction
from itertools import permutations, product
from math import gcd
from pathlib import Path
from flint import fmpq_mpoly, fmpz_poly, nmod_poly
from sympy import primerange
from four_height import EXCLUDED, R, load_rows, tag

def branch_forms(f,genus):
    dk,dr=map(int,f.degrees());disc=f.discriminant("k");cert=iter(genus["fibres"])
    entries=[]
    for fac,order in [*disc.factor()[1],(None,2*(dk-1)*dr-int(disc.degrees()[1]))]:
        order=int(order)
        if not order:continue
        n=1 if fac is None else int(fac.degrees()[1])
        delta=0
        if order>1:
            name,degree,j,delta=next(cert);assert (degree,j)==(n,order) and delta is not None
            if fac is None:assert name=="infinity"
            elif n==1:
                root=Fraction(name)
                assert int(fac.to_dict().get((0,0),0))*root.denominator+int(fac.to_dict()[(0,1)])*root.numerator==0
        b=order-2*delta
        if not b:continue
        poly=None if fac is None else fmpz_poly([int(fac.to_dict().get((0,i),0)) for i in range(n+1)])
        entries.append((n,b,poly))
    assert next(cert,None) is None
    assert sum(n*b for n,b,_ in entries)==2*dk+2*genus["high"]-2
    return entries

def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def frame(a,b,c):
    # Sends a,b,c to 0,infinity,1.
    h=cross(c,b);j=cross(c,a)
    return (h*a[1],-h*a[0],j*b[1],-j*b[0])
def mat_between(src,dst,p):
    a,b,c,d=src;e,f,g,h=dst
    mat=[(h*a-f*c)%p,(h*b-f*d)%p,(e*c-g*a)%p,(e*d-g*b)%p]
    scale=pow(next(v for v in mat if v),-1,p)
    return tuple(v*scale%p for v in mat)
def project(M,z,p):
    a,b,c,d=M;x,y=z
    d=(c*x+d*y)%p
    return ((a*x+b*y)*pow(d,-1,p)%p,1) if d else (1,0)

def stabilizer(entries,p):
    total=nmod_poly([1],p);cols={};forms={}
    for n,b,f in entries:
        label=(n,b)
        deg,acc=forms.get(label,(0,nmod_poly([1],p)))
        if f is None:cols[(1,0)]=label;forms[label]=(deg+1,acc);continue
        poly=nmod_poly(list(map(int,f.coeffs())),p)
        if poly.degree()!=n:return
        total*=poly;forms[label]=(deg+n,acc*poly)
        for a,_ in poly.roots():cols[int(a),1]=label
    if total.gcd(total.derivative()).degree()!=0 or len(cols)<3:return
    opts={z:[a for a in cols if cols[a]==c] for z,c in cols.items()}
    keys=sorted(cols,key=lambda z:len(opts[z]))[:3];src=frame(*keys);out=set()
    for a,b,c in product(*(opts[i] for i in keys)):
        if len({a,b,c})!=3:continue
        M=mat_between(src,frame(a,b,c),p)
        if not all(cols.get(project(M,z,p))==v for z,v in cols.items()):continue
        A=nmod_poly([M[1],M[0]],p);B=nmod_poly([M[3],M[2]],p)
        for deg,f in forms.values():
            g=sum(int(v)*A**i*B**(deg-i) for i,v in enumerate(f.coeffs()))
            if g*f.leading_coefficient()!=f*g.leading_coefficient():break
        else:out.add(M)
    return out

def rational_base_maps(entries,bounds):
    # Check every small integral candidate against the reduction and exact binary forms.
    p,solutions=bounds
    if len(solutions)==1:return [(1,0,0,1)]
    groups={}
    for n,b,f in entries:
        degree,poly=groups.get((n,b),(0,fmpz_poly([1])))
        groups[n,b]=(degree+n,poly if f is None else poly*f)
    out=[]
    for u in product(range(-4,5),repeat=4):
        a,b,c,d=u
        if a*d==b*c or gcd(*u)!=1 or next(z for z in u if z)<0:continue
        sc=pow(next(z for z in u if z)%p,-1,p)
        if tuple(z*sc%p for z in u) not in solutions:continue
        x=fmpz_poly([0,1]);A=a*x+b;B=c*x+d
        for deg,f in groups.values():
            h=sum(int(v)*A**i*B**(deg-i) for i,v in enumerate(f.coeffs()))
            if h*f.leading_coefficient()!=f*h.leading_coefficient():break
        else:out.append(u)
    return out

def regular_counts(f,p):
    dk,dr=map(int,f.degrees());terms=f.to_dict();out={}
    for j in range(p):
        cc=[0]*(dk+1)
        for (i,t),c in terms.items():cc[int(i)]=(cc[int(i)]+int(c)*pow(j,int(t),p))%p
        pol=nmod_poly(cc,p)
        if pol.degree()==dk and pol.gcd(pol.derivative()).degree()==0:
            out[j]=len(pol.roots())
    return out

def main():
    rows=load_rows()
    source={tag(s):fmpq_mpoly(s,R) for row in rows.values() for _,s in row["factors"] if s not in EXCLUDED}
    genus={k:json.loads(Path("four_genera",k+".json").read_text()) for k in source}
    for path in ["four_diagonal","four_swap","four_quotient"]:
        for k,r in json.loads(Path(path+".json").read_text()).items():
            sk=k+"/"+path;source[sk]=fmpq_mpoly(r["F"],R);genus[sk]=r["genus"]
    dst=Path("four_fibre_symmetries.json")
    out=json.loads(dst.read_text()) if dst.exists() else {}
    for k,f in source.items():
        d=int(f.degrees()[0]);rec={}
        if k in out or genus[k]["high"]<=1:continue
        forms=branch_forms(f,genus[k]);best=None
        for p in primerange(31,4000):
            h=stabilizer(forms,p)
            if h and (best is None or len(h)<len(best[1])):best=(p,h)
            if h and (len(h)==1 or (p>179 and len(h)==2)):break
        assert best
        p,h=best
        rec.update(base_upper_bound=len(h),good_prime=p,base_maps=rational_base_maps(forms,best))
        remaining=[M for M in rec["base_maps"] if M!=(1,0,0,1)]
        rec["involution_over_identity"]="odd projection degree" if d%2 else None
        refuted=[]
        for q in primerange(7,150):
            if rec["involution_over_identity"] and not remaining:break
            counts=regular_counts(f,q)
            if not rec["involution_over_identity"]:
                for j,v in counts.items():
                    if v%2:
                        rec["involution_over_identity"]=[q,j,v];break
            for M in remaining[:]:
                if (M[0]*M[3]-M[1]*M[2])%q==0:continue
                for j,v in counts.items():
                    val,den=project(M,(j,1),q)
                    if den and val in counts and counts[val]!=v:
                        refuted.append(dict(M=M,p=q,r=j,counts=[v,counts[val]]));remaining.remove(M);break
        rec.update(refuted=refuted,possible_base_lifts=remaining)
        out[k]=rec
        Path("four_fibre_symmetries.json").write_text(json.dumps(out,indent=1))
        print(k,d,len(h),rec["involution_over_identity"],remaining,flush=True)

if __name__=="__main__":main()
