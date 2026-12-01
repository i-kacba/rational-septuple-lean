"""Exact signed-r sieve and original seven-entry lifts of the symmetric DKMS projection."""
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import json,subprocess,sys
import numpy as np
from sympy import primerange
from flint import fmpq,fmpq_poly
from four_dkms_symmetric import DIR,ROW,build,system
from four_height import R,fmpq_mpoly,ratroots,root
from four_decode import regular,equations
from four_physical_masks import h_roots
from four_low_physical import factor_proof,coeffs
from four_genus import get_genus
from four_branch import absolute,regular as regp
from four_low_batch import H,encode
from four_low_queue import join,ledger_exclusions

ROW_IDS=tuple(map(int,ROW.split(",")))
def pcoords(m,p):
    return np.r_[np.arange(m),np.ones(m//p,dtype=int)],np.r_[np.ones(m,dtype=int),np.arange(0,m,p)]
def table(a,b,n,m):
    bpow=np.ones((n+1,len(b)),dtype=np.int64)
    apow=np.ones_like(bpow)
    for i in range(1,n+1):apow[i]=apow[i-1]*a%m;bpow[i]=bpow[i-1]*b%m
    return apow*bpow[::-1]%m
def valid_mod(r,u,d,p,squares):
    if p in (r,u,d) or r in (0,1,p-1):return True
    B=(r+1)**2%p;P=(r*r*u-1)%p;Q=(u-1)%p;Z=(r*r*u-B)%p;D=P*Q*Z*B%p
    if not D:return True
    scale=squares.get(D)
    if scale is None:return False
    inv=pow(scale,-1,p)
    a,b,c=[v*inv%p for v in (P*Q*B,P*Z,Q*Z)]
    x1=d*inv%p;four=[x1,a,b,c]
    if any((1+t*v)%p not in squares for t,v in combinations(four,2)):return False
    def quadratic(xs):
        C,J,K=[regp([*xs,z],p) for z in (0,1,-1)]
        M=(J-K)*((p+1)//2)%p;L=(J-M-C)%p
        return L,M,C
    def roots(t):
        L,M,C=t
        S=squares.get((M*M-4*L*C)%p)
        if S is None:return []
        return [(-M+sign*S)*pow(2*L,-1,p)%p for sign in (-1,1)]
    t=quadratic(four)
    if not t[0]:return True
    ef=roots(t)
    if not ef:return False
    for v in roots(quadratic([x1,a,b])):
        xs=[v,x1,*ef,a,b,c]
        if all((1+x*y)%p in squares for x,y in combinations(xs,2)) and all(not regp([xs[i] for i in inds],p) for _,inds in equations(ROW_IDS)):return True
    return False
def mask(f,Fs,validator=valid_mod):
    dk,dr=map(int,f.degrees());cf=np.zeros((dk+1,dr+1),dtype=np.int64)
    polys=f.to_dict();bits={}
    for p in (2,*primerange(3,252)):
        m={2:128,3:81,5:25,7:49}.get(p,p)
        for ij,c in polys.items():cf[ij]=int(c)%m
        a,b=pcoords(m,p);A=a[:,None];B=b[:,None];M=a[None,:];N=b[None,:]
        plane=(table(a,b,dk,m).T@cf%m@table(a,b,dr,m))%m
        sq=np.zeros(m,dtype=bool);sq[np.arange(m)**2%m]=True
        t=(M*M*A-N*N*B)%m;z=(M*M*A-(M+N)**2*B)%m
        ok=(plane==0)&sq[A*B%m]&sq[((B*t%m)*((A-B)*z%m))%m]
        U,T=np.nonzero(ok)
        if m==p and p<=127 and len(U):
            residues={i*i%p:i for i in range(p)}
            ds=h_roots(Fs[0],U,T,p)&h_roots(Fs[1],U,T,p)
            allowed=set()
            for idx,d in zip(*np.nonzero(ds)):
                r=int(T[idx])
                if r not in allowed and validator(r,int(U[idx]),int(d),p,residues):allowed.add(r)
        else:allowed=set(map(int,T))
        bits[p]=(m,{t for t in allowed if t<m},{(t-m)*p for t in allowed if t>=m})
    return encode(bits)
def mp_roots(f,r):
    dr=int(f.degrees()[1]);dk=int(f.degrees()[0]);a,b=r.as_integer_ratio()
    co=[0]*(dk+1)
    for (i,j),v in f.to_dict().items():co[i]+=int(v)*a**j*b**(dr-j)
    return ratroots(fmpq_poly(co))
def decode(r,U):
    if r in (-1,0,1) or not root(U):return []
    ctx,D,board,siblings,V,W,Fs=system()
    at={'U':fmpq(*U.as_integer_ratio()),'r':fmpq(*r.as_integer_ratio())}
    def specialize(f):
        g=f.subs(at);return fmpq_poly([g.to_dict().get((i,0,0),0) for i in range(int(g.degrees()[0])+1)]) if g else fmpq_poly()
    scale=root(Fraction(str(specialize(D)[0])))
    if not scale:return []
    A,B=[prod((specialize(f) for f in side),start=fmpq_poly([1])) for side in Fs]
    g=A.gcd(B);assert g,"unrestricted exterior coordinate"
    out=[]
    for d in ratroots(g):
        def at_d(f):return Fraction(str(specialize(f)(fmpq(*d.as_integer_ratio()))))
        l,m,n=[at_d(f) for f in siblings]
        if not l:continue
        imag=root(m*m-4*l*n)
        if imag is None:continue
        e,f=(-m+imag)/(2*l),(-m-imag)/(2*l)
        gcd=None
        for cond in (V,W):
            a,b,c=[fmpq(*at_d(g).as_integer_ratio()) for g in cond];eq=fmpq_poly([c,b,a]);gcd=eq if gcd is None else gcd.gcd(eq)
        assert gcd
        for spare in ratroots(gcd):
            for y,z in set(((e,f),(f,e))):
                a,b,c=[at_d(v) for v in board[1:]]
                xs=[v/scale for v in (spare,d,y,z,a,b,c)];edges=[1+i*j for i,j in combinations(xs,2)]
                out.append(dict(r=str(r),U=str(U),d=str(d),entries=list(map(str,xs)),ordinary=bool(all(xs) and len(set(xs))==7 and all(edges)),marks=all(regular([xs[t] for t in ids])==0 for _,ids in equations(ROW_IDS)),squares=sum(root(v) is not None for v in edges)))
    return out
def global_guards():
    ctx,D,(d,a,b,c),(L,M,N),V,W,_=system()
    labels=[('exterior zero',N),('exterior coincidence',M*M-4*L*N),('zero exterior edge',N+L*D)]
    for i,v in enumerate([d,a,b,c]):
        labels.append((f'exterior coincides with board {i}',L*v*v+M*v+N))
        labels.append((f'zero edge to board {i}',L*D*D-M*D*v+N*v*v))
    return labels
def exceptional(key,polys,Fs):
    from four_low_exceptions import pol
    F=polys[key];vs=[v for k,v in polys.items() if k!=key]
    for f in Fs[0]:vs.append(min((q for q in coeffs(f) if q and q%F),key=lambda q:len(q.to_dict())))
    rs=set()
    for v in vs:
        s=F.resultant(v,"k");assert s;rs.update(ratroots(pol(s,1)))
    return sorted(map(str,rs)),[t for r in rs if r not in (-1,0,1) for u in mp_roots(F,r) for t in decode(r,u)]
def sibling_exclusions(m,polys,guard,skip=()):
    from four_low_exceptions import pol
    _,_,(_,_,b,_),_,V,W,Fs=system()
    e,h,g=V;a,c,n=W
    assert not e*b*b+h*b+g
    # Distinctness forces e*w = -h-e*b even when e specializes to zero.
    z=-h-e*b
    residual=(a*z*z+c*z*e+n*e*e).factor()[1]
    assert residual==[(Fs[1][1],1)]
    retained={k for k,pairs in m['pairs'].items() if any(j==1 for i,j,mult in pairs) and guard%polys[k]}
    proofs={}
    for k,F in polys.items():
        if k in skip or k in retained or not guard%F:continue
        rs=set()
        for j in retained:
            res=F.resultant(polys[j],"k");assert res
            rs.update(ratroots(pol(res,1)))
        pairs=[(r,u) for r in sorted(rs) if r not in (-1,0,1) for u in mp_roots(F,r)
               if root(u) and any(not polys[j](fmpq(*u.as_integer_ratio()),fmpq(*r.as_integer_ratio())) for j in retained)]
        tr=[t for r,u in pairs for t in decode(r,u)]
        assert not any(t['ordinary'] and t['marks'] and t['squares']==21 for t in tr)
        proofs[k]=dict(method="forced other fifth and finite intersections",retained=sorted(retained),candidate_r=sorted(map(str,rs)),pairs=[[str(r),str(u)] for r,u in pairs],trace=tr)
    return proofs
def main():
    m=build();_,_,_,_,_,_,Fs=system();polys={k:fmpq_mpoly(s.replace("U","k"),R) for k,s in m["forms"].items()}
    k,r=R.gens();guard=k*r*(r-1)*(r+1)*(k-1)*(r*r*k-1)*(r*r*k-(1+r)**2)
    excluded=sibling_exclusions(m,polys,guard,ledger_exclusions(ROW))
    ans={};traces=[]
    for key,F in polys.items():
        dest=DIR/(key+".dkms.json")
        proofs=ledger_exclusions(ROW)
        if dest.exists():
            rec=json.loads(dest.read_text())
            if rec['method']!='ledger exclusion' or key in proofs:
                if key in excluded:
                    rec['all_height']=excluded[key];dest.write_text(json.dumps(rec,indent=1))
                ans[key]=rec;traces+=rec.get('trace',[]);continue
        if key in proofs:
            rec=dict(method='ledger exclusion',proofs=proofs[key])
        elif not guard%F:
            rec=dict(method="ordinary chart guard",genus=dict(low=0,high=0,exact=True))
        else:
            g=get_genus(str(F));g["abs_certificate"]=g["abs_certificate"] or absolute(str(F))
            rec=dict(genus=g)
            if key in excluded:
                rec['all_height']=excluded[key]
            elif g["low"]<=3:
                proof=factor_proof(F,Fs,global_guards(),m['pairs'][key]);rec['generic_h']=proof
                print('generic',key,proof,flush=True)
                if all(t["guard"] for t in proof):
                    rs,ex=exceptional(key,polys,Fs);rec.update(method="generic guard and exceptional fibres",candidate_r=rs,trace=ex)
            if "method" not in rec:
                raw=mask(F,Fs)
                from four_low_batch_replay import simple_lift,check_box
                lines=[]
                for l in raw.splitlines():
                    a=l.split();p=int(a[0])
                    lines.append(l+(" "+str(int(bool(a[1][-1]=="1" and simple_lift(F,p)))) if len(a)==2 else ""))
                raw="\n".join(lines)+"\n"; check_box(raw)
                path=DIR/(key+".dkms.mask");path.write_text(raw);sfile=DIR/(key+".dkms.fractions")
                with sfile.with_suffix(".tmp").open("w") as out:subprocess.run(["./four_vector_sieve",str(H),str(H),str(path)],stdout=out,check=True)
                sfile.with_suffix(".tmp").replace(sfile)
                fracs=[Fraction(*map(int,l.split())) for l in sfile.read_text().splitlines()];pairs=[];trace=[]
                for r0 in fracs:
                    if r0 in (-1,0,1):continue
                    for u0 in mp_roots(F,r0):
                        pairs.append([str(r0),str(u0)]);trace.extend(decode(r0,u0))
                rec.update(method="finite signed ratio",height=H,projective_survivors=len(fracs),pairs=pairs,trace=trace)
        traces+=rec.get("trace",[]);ans[key]=rec;dest.write_text(json.dumps(rec,indent=1));print(key,rec["method"],rec.get("projective_survivors"),flush=True)
    hits=[v for v in traces if v['ordinary'] and v['marks'] and v['squares']==21]
    out=DIR/"dkms_result.json";out.write_text(json.dumps(dict(row=ROW,factors=ans,hits=hits),indent=1))
    def publish(rows):
        row=next(r for r in rows if r["family"]=="four marks" and r["key"]==ROW)
        assert row["claimed_by"]=="refl"
        row["projection_search"]=f"H(r)<=1000000; DKMS signed ratio; {len(ans)} factors including guards; {len(hits)} septuples"
        if "search_status" in row:row["search_status"]="searched("+row["projection_search"]+")"
        if str(out) not in row["source"]:row["source"]+="; "+str(out)
        return True
    join(publish)
if __name__=="__main__":main()
