"""Find isolated boundary places over number fields using the signed initial equations."""
import json
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
from fractions import Fraction
from cypari2 import Pari
from four_boundary import chart, check, equations, key_string, normeq
from four_dyadic_model import target

P=Pari()
P.allocatemem(64000000,400000000,silent=True)
X,Y=P("x"),P("y")
ONE=P(1)
def multiply(items):
    a=ONE
    for v in items:a*=v
    return a

def affine_families(low,relations):
    """Choose signs of the small square roots along a spanning forest."""
    rem=list(relations);parts=[]
    seen=set()
    for root in low:
        if root in seen:continue
        vertices={root};tree=[]
        while True:
            e=next((e for e in rem if len(e)==2 and len(set(e)&vertices)==1),None)
            if e is None:break
            rem.remove(e);i,j=e
            if j in vertices:i,j=j,i
            tree.append((i,j));vertices.add(j)
        other=[e for e in rem if set(e)<=vertices]
        if len(other)>1:return
        for e in other:rem.remove(e)
        seen|=vertices;parts.append((root,tree,other))
    choices=[]
    for root,tree,other in parts:
        current=[]
        for signs in product((-1,1),repeat=len(tree)):
            off={root:0}
            for (i,j),sign in zip(tree,signs):off[j]=off[i]+sign
            if not other:
                current.append((off,None));continue
            e=other[0]
            vals=[Fraction(sign*2-off[e[0]]) for sign in (-1,1)] if len(e)==1 else [
                Fraction(s-off[e[0]]-off[e[1]],2) for s in (-1,1)]
            for z in vals:
                if all(z+h for h in off.values()):current.append((off,z))
        choices.append(current)
    for sel in product(*choices):
        free=sum(z is None for off,z in sel)
        if free>2:continue
        variables=iter((Y,) if free==1 else (X,Y));U={}
        for off,z in sel:
            a=next(variables) if z is None else P(z.numerator)/z.denominator
            U.update({j:a+b for j,b in off.items()})
        yield U,free

def univar_factors(f):
    if not f or f.poldegree(Y)<1:return []
    return [h for h in f.factor()[0] if h.poldegree(Y)>0]

@lru_cache(maxsize=16384)
def solve_polys(n,strings):
    fs=list(map(P,strings))
    if n==0:return [("y","0","0")] if not fs else []
    if len(fs)!=n:return []
    if n==1:return [(str(h),"0",str(P.Mod(Y,h).lift())) for h in univar_factors(fs[0])]
    a,b=fs
    out=[]
    for mix in (0,1):
        A=a.subst(Y,Y+mix*X);B=b.subst(Y,Y+mix*X)
        res=A.polresultant(B,X)
        if not res:continue
        for h in univar_factors(res):
            z=P.Mod(Y,h)
            aa=sum(A.polcoef(i,X).subst(Y,z)*X**i for i in range(int(A.poldegree(X))+1))
            bb=sum(B.polcoef(i,X).subst(Y,z)*X**i for i in range(int(B.poldegree(X))+1))
            if not aa or not bb: g=aa or bb
            else:g=P.gcd(aa,bb)
            if g and g.poldegree(X)==1:
                x=-g.polcoef(0,X)/g.polcoef(1,X);y=z+mix*x
                out.append((str(h),str(x.lift()),str(y.lift())))
    return list(dict.fromkeys(out))

@lru_cache(None)
def prime_roots(hs):
    from sympy import primerange
    h=P(hs)
    result=[]
    for p in primerange(1009,1750):
        if int(h.pollead())%p==0:continue
        for z in h.polrootsmod(p):
            x=int(z)
            if int(h.deriv(Y).subst(Y,x))%p:result.append((p,x))
        if len(result)>=3:break
    return result

def field_id(h):
    if h.poldegree()==1:return "Q"
    if h.poldegree()==2:return "sqrt "+str(h.poldisc().core())
    return str(P.polredabs(h))

def residue(a,p,z):
    f=a.lift().subst(Y,z)
    return int(f.numerator())*pow(int(f.denominator()),-1,p)%p

def find(k,limit):
    found={};bad=set()
    for sz in (4,3,2,5,6):
        for B in combinations(range(7),sz):
            data=chart(k,B)
            if data is None:continue
            rels,tree,rest=data;low=tuple(sorted(set(range(7))-set(B)))
            if len(rest)>limit:continue
            for U,n in affine_families(low,rels):
                assert n==len(rest)
                edges=(*tree,*rest)
                coeff=[multiply(U[h] for h in low if h not in small) for i,j,small in edges]
                for ss in product((-1,1),repeat=len(edges)-1):
                    signs=(1,*ss);offset={B[0]:P(0)}
                    for e,(i,j,_) in enumerate(tree):offset[j]=offset[i]+signs[e]*coeff[e]
                    fs=[]
                    for e,(i,j,_) in enumerate(rest,len(tree)):
                        f=offset[j]-offset[i]-signs[e]*coeff[e]
                        if not f:continue
                        for z in U.values():
                            if z.type()!="t_POL":continue
                            var=z.variable()
                            while f and f.subst(var,-z.polcoef(0,var))==0:
                                f=f/z
                        fs.append(str(f))
                    for hs,as_,bs in solve_polys(n,tuple(fs)):
                        h=P(hs)
                        z=P.Mod(Y,h);A=P(as_).subst(Y,z);D=P(bs).subst(Y,z)
                        us={i:((a.subst(X,A) if n==2 and a.variable()==X else a.subst(Y,D)) if a.type()=="t_POL" else a) for i,a in U.items()}
                        if not all(us.values()):continue
                        w={B[0]:P(0)}
                        for e,(i,j,small) in enumerate(tree):
                            w[j]=w[i]+2*signs[e]/multiply(us[l] for l in small)
                        v=[w[i] if i in B else 1/us[i]**2-1 for i in range(7)]
                        identity=(B,hs,tuple(str(a.lift()) for a in v))
                        if identity in bad:continue
                        bad.add(identity)
                        if any(normeq(eq,B,0,v) for eq in equations(k)):continue
                        fld=field_id(h)
                        if fld in found:continue
                        for p,root in prime_roots(hs):
                            try:vr=[Fraction(residue(a,p,root)) for a in v]
                            except ValueError:continue
                            cert=check(k,B,vr,p)
                            if cert:
                                found[fld]=dict(H=hs, big=B,v=[str(a.lift()) for a in v],
                                                units=[str(us[i].lift()) for i in low],test_prime=p,
                                                root_mod_p=root,jet=cert["jet"],precision=cert["precision"])
                                break
                        if "Q" in found:return found
    return found

def main():
    import sys
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 2
    dest=Path("four_algebraic_places");dest.mkdir(exist_ok=True)
    old=set(json.loads(Path("four_boundary_places.json").read_text()))|set(json.loads(Path("four_empty.json").read_text()))
    for k in target():
        key=key_string(k)
        if key in old:continue
        file=dest/(key+".json")
        if file.exists() and json.loads(file.read_text())["limit"]>=limit:continue
        fields=find(k,limit)
        file.write_text(json.dumps(dict(limit=limit,fields=fields),indent=1))
        print(key,list(fields),flush=True)

if __name__=="__main__":
    main()
