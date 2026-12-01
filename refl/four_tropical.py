"""Ordinary branches with independently scaled pole clusters and optional double zeros."""
import json
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import gcd,isqrt,prod
from pathlib import Path
from flint import fmpz_mpoly_ctx
from four_dyadic_model import equations, systems,target,terms,key_string
from four_local_update import conclusions

R=fmpz_mpoly_ctx.get(("t",*(f"z{i}" for i in range(7))))
t,*Z=R.gens()
def shape(k,B):
    b=set(B);special=[];edges=[];other=[]
    for typ,blk in equations(k):
        ids=set(sum(blk,()) if typ=="P" else blk);n=len(b&ids)
        if typ=="P":
            if n==3:special.append((next(iter(ids-b)),typ,blk))
            elif n in (1,2) and all(not set(a)<=b for a in blk):other.append((typ,blk))
            else:return
        elif n==4 and len(blk)==5:special.append((next(iter(ids-b)),typ,blk))
        elif n==3:other.append((typ,blk))
        elif n==2:edges.append((*sorted(b&ids),tuple(sorted(ids-b))))
        else:return
    tiny=tuple(sorted({i for i,_,_ in special}));tree=[];rest=[];comp={}
    for root in B:
        if root in comp:continue
        comp[root]=root
        while True:
            e=next((e for e in edges if (e[0] in comp)!=(e[1] in comp)),None)
            if e is None:break
            edges.remove(e);i,j,lo=e
            if j in comp:i,j=j,i
            tree.append((i,j,lo));comp[j]=root
    return tuple(sorted(comp.items())),tiny,tree,edges,special,other

def options(k,B,data,p):
    comp,tiny,tree,rest,special,other=data
    C=dict(comp);roots=sorted(set(C.values()));small=sorted(set(range(7))-set(B)-set(tiny))
    sq={a*a%p:a for a in range(1,p)};invs={i:pow(i,-1,p) for i in range(1,p)}
    for scales in product(sq,repeat=len(roots)-1):
        alpha=dict(zip(roots,[1,*scales]));A={j:alpha[i] for j,i in comp}
        available=[s for s in range(p) if all((1+a*s)%p in sq for a in alpha.values())]
        signs={}
        for i,kind,g in special:
            if kind=="R":
                c=prod(A[j] for j in g if j in C)
            else:
                two,one=sorted(g,key=lambda z:-len(set(z)&set(B)))
                c=prod(A[j] for j in two)*A[next(j for j in one if j in C)]**2
            d=4*invs[c%p]%p
            choices={sq[d],-sq[d]%p}
            signs[i]=signs.get(i,choices)&choices
        if any(not v for v in signs.values()):continue
        for vals in product(available,repeat=len(small)):
            c=dict(zip(small,vals));c.update(dict.fromkeys(tiny,0));valid=True
            for typ,blk in other:
                if typ=="P":
                    def pair(a):
                        return prod(A[j] if j in C else c[j] for j in a) if any(j in C for j in a) else 0
                    a,d=map(pair,blk)
                    f=(a*d-1)**2-4*(1+a)*(1+d)
                else:
                    aa=[A[j] for j in blk if j in C];bb=[c[j] for j in blk if j not in C]
                    u=prod(aa)
                    f=(sum(aa)-(u*prod(bb) if len(bb)==2 else 0))**2-4*(sum(i*j for i,j in combinations(aa,2))+u*sum(bb))
                if f%p:
                    valid=False;break
            if not valid:continue
            lengths=[2*prod(sq[(1+A[i]*c[j])%p] for j in lo)%p for i,_,lo in (*tree,*rest)]
            for ss in product((-1,1),repeat=len(tree)):
                offset=dict.fromkeys(roots,0)
                for (i,j,_),d,sign in zip(tree,lengths,ss):offset[j]=(offset[i]+sign*d)%p
                if any(((offset[i]-offset[j])**2-d*d)%p for (i,j,_),d in zip(rest,lengths[len(tree):])):continue
                for extra in product(*(signs[i] for i in tiny)):
                    v={**c,**offset,**alpha,**dict(zip(tiny,extra))}
                    yield [v[i] for i in range(7)]

@lru_cache(maxsize=1024)
def transform(eq,comp,tiny):
    C=dict(comp);roots=set(C.values());primary=min(roots)
    coords=[];powers=[]
    for i in range(7):
        if i not in C:z=t**(3 if i in tiny else 2)*Z[i]
        else:
            a=1 if C[i]==primary else Z[C[i]]
            z=a+(0 if i in roots else t*Z[i])
        coords.append(z);powers.append([1,z,z*z])
    ts=terms(eq);total=max(sum(m) for m,c in ts)
    poly=sum(c*t**(total-sum(m))*prod(powers[i][e] for i,e in enumerate(m) if e) for m,c in ts)
    poly=poly//t**int(poly.term_content().degrees()[0])
    return poly

def invmod(rows,p,m):
    a=[[int(v)%m for v in row]+[int(i==j) for j in range(6)] for i,row in enumerate(rows)]
    for j in range(6):
        k=next((i for i in range(j,6) if a[i][j]%p),None)
        if k is None:return
        a[j],a[k]=a[k],a[j];u=pow(a[j][j],-1,m);a[j]=[z*u%m for z in a[j]]
        for i in range(6):
            if i!=j and a[i][j]:
                h=a[i][j];a[i]=[(b-h*c)%m for b,c in zip(a[i],a[j])]
    return [row[6:] for row in a]

def newton(F,G,cols,v,p,n,T):
    x=v.copy();d=1
    while d<n:
        e=min(2*d,n);m=p**e;z=(T,*x);rhs=[int(f(*z))%m for f in F]
        if any(y%p**d for y in rhs):return
        I=invmod([[g(*z) for g in row] for row in G],p,m)
        if I is None:return
        for i,row in zip(cols,I):x[i]=(x[i]-sum(a*b for a,b in zip(row,rhs)))%m
        d=e
    assert all(int(f(T,*x))%p**n==0 for f in F)
    return x

def reconstruct(x,m):
    a,b,u,v=m,x,0,1
    while 2*b*b>m:
        q=a//b;a,b=b,a-q*b;u,v=v,u-q*v
    if not v or abs(v)>10000 or abs(b)>10000 or gcd(b,v)!=1 or (b-x*v)%m:return
    return Fraction(b,v)

def qvalue(f,v):
    return sum(int(c)*prod(v[i]**int(e) for i,e in enumerate(m[1:]) if e)
               for m,c in f.to_dict().items() if m[0]==0)

def square(a):
    return a>0 and isqrt(a.numerator)**2==a.numerator and isqrt(a.denominator)**2==a.denominator

def physical(comp,tiny,v,T):
    C=dict(comp);primary=min(C.values())
    return [(Fraction(1 if C[i]==primary else v[C[i]],T)+(0 if i==C[i] else v[i])) if i in C else v[i]*T**(2 if i in tiny else 1) for i in range(7)]

def separated(k,comp,tiny,v,p,n,T):
    C=dict(comp);x=physical(comp,tiny,v,T);prec=p**n
    # T*x_i is integral. Certify the open guards at the retained precision.
    z=[int(a*T) for a in x]
    if any(a%prec==0 for a in z) or len({a%prec for a in z})!=7:return False
    return all((prod(z[i] for i in sum(b,()))-T**4)%prec for typ,b in equations(k) if typ=="P")

def test(k,B,data,p,v,systems_list,local_only,need_local):
    comp,tiny,*_=data;C=dict(comp);cols=[i for i in range(7) if i!=B[0]]
    for mode,F,G in systems_list:
        if any(int(f(0,*v))%p for f in F):continue
        if invmod([[g(0,*v) for g in row] for row in G],p,p) is None:continue
        n=20 if p>=7 else 32
        if not local_only:
            a=newton(F,G,cols,v,p,n,0)
            q=[reconstruct(z,p**n) for z in a]
            if all(z is not None for z in q) and all(qvalue(f,q)==0 for f in F):
                A=[1 if j==B[0] else q[j] for j in set(C.values())]
                if all(square(Fraction(z)) for z in A) and all(square(1+z*q[j]) for z in A for j in range(7) if j not in C and j not in tiny):
                    for step in (p,p*p):
                        y=newton(F,G,cols,v,p,12,step)
                        if separated(k,comp,tiny,y,p,12,step):
                            return "rational",dict(comp=comp,tiny=tiny,v=list(map(str,q)),system=mode,p=p,T=step,n=12,jet=y)
        if not need_local:continue
        for step in (p,p*p):
            y=newton(F,G,cols,v,p,n,step)
            if not separated(k,comp,tiny,y,p,n,step):continue
            # Re-certify at the original seven physical coordinates, with arbitrary valuations.
            from four_dyadic_verify import vp,certify
            x=physical(comp,tiny,y,step);w=[vp(z,p) for z in x]
            u=[int(z/Fraction(p)**a) for z,a in zip(x,w)]
            proof=certify(k,p,w,u,equations(k))
            if proof:return "local",dict(w=w,u=u,n=proof[0],e=proof[1],system="original")
    return None

def main():
    import sys
    primes=list(map(int,sys.argv[1:])) or [7,5,11,3,13]
    root=Path("four_tropical_places");root.mkdir(exist_ok=True)
    old=set(json.loads(Path("four_boundary_places.json").read_text()))|set(json.loads(Path("four_empty.json").read_text()))
    old|=set(conclusions()[0])
    for p in primes:
        for k in target():
            key=key_string(k)
            if key in old:continue
            file=root/(key+".json");record=json.loads(file.read_text()) if file.exists() else {}
            if "rational" in record or p in record.get("tried",[]):continue
            local=p==3
            for size in (4,3,5,2,6):
                if "rational" in record or local and str(p) in record.get("local",{}):break
                for B in combinations(range(7),size):
                    data=shape(k,B)
                    if data is None:continue
                    comp,tiny,*_=data
                    if p>=11 and len(set(dict(comp).values()))>=5:continue
                    fg=None
                    for v in options(k,B,data,p):
                        if fg is None:
                            cols=[i for i in range(7) if i!=B[0]];fg=[]
                            orig,tree=systems(k)
                            for mode,eq in ([("vieta",tree),("original",orig)] if orig!=tree else [("original",orig)]):
                                F=[transform(e,comp,tiny) for e in eq]
                                G=[[f.derivative("z"+str(i)) for i in cols] for f in F]
                                fg.append((mode,F,G))
                        hit=test(k,B,data,p,v,fg,local,str(p) not in record.get("local",{}))
                        if not hit:continue
                        name,cert=hit
                        if name=="rational":record[name]=cert
                        else:record.setdefault("local",{})[str(p)]=cert
                        file.write_text(json.dumps(record))
                        if name=="rational" or local:break
                    if "rational" in record or local and str(p) in record.get("local",{}):break
            record.setdefault("tried",[]).append(p)
            file.write_text(json.dumps(record))
            print(key,p,"rational" if "rational" in record else sorted(record.get("local",{})),flush=True)

if __name__=="__main__":main()
