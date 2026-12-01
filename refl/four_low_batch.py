"""Million-height exact search on a newly claimed Piezas row."""
import argparse,json,os,subprocess,sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from math import prod
import numpy as np
from sympy import primerange
from four_height import R,EXCLUDED,fmpq_mpoly,fmpq_poly,ratroots,factor_fibres
from four_low_model import build
from four_low_queue import ROOT,claim,publish,ledger_exclusions,row_search_lock
from four_piezas_plane import make_chart,make,tuples
from four_low_lifts import decode
from four_physical_masks import plane_pairs,h_roots,physical
from four_prime_power_masks import masks as powers
from four_vector_replay import parse

H=1000000
def factor_mask(f,sys,blocks,edge_forms=(),last=251):
    bits={}
    for p in primerange(3,last+1):
        ks,rs=plane_pairs(f,p)
        if p<=(127 if last==251 else 251) and len(ks):
            ok=h_roots(sys[0],ks,rs,p)&h_roots(sys[1],ks,rs,p)
            sq={j*j%p:j for j in range(p)};allowed=set()
            from four_projective_edges import admissible
            ix,hs=np.nonzero(ok)
            good=admissible(edge_forms,hs,ks[ix],rs[ix],p)
            for u,h in zip(ix[good],hs[good]):
                r=int(rs[u])
                if r not in allowed and physical(r,int(ks[u]),int(h),p,sq,blocks):allowed.add(r)
        else:allowed=set(map(int,rs))
        bits[p]=(p,{i for i in allowed if i!=p},{0} if p in allowed else set())
    for p,e in [(2,7),(3,4),(5,2),(7,2)]:
        mod=p**e;v=powers(f,p,e);_,aa,bb=bits.get(p,(p,set(range(p)),{0}))
        bits[p]=(mod,{i for i in v["finite"] if i%p in aa},{i for i in v["inverse"] if 0 in bb})
    return bits
def encode(bits):
    rows=[]
    for p,(m,a,b) in sorted(bits.items()):
        s="".join("1" if i in a else "0" for i in range(m))
        if p==m:rows.append(f"{p} {s}"+("1" if 0 in b else "0"));continue
        z="".join("1" if i in b else "0" for i in range(m));rows.append(f"{p} {m} {s} {z}")
    return "\n".join(rows)+"\n"
def union(M,N):
    return {p:(m,a|N[p][1],b|N[p][2]) for p,(m,a,b) in M.items()}
def estimate(M):
    return H**2*1.25*prod((len(a)+len(b))/(m+m//p) for p,(m,a,b) in M.items())
def decode_mask(raw):
    return {p:(m,{i for i,x in enumerate(a) if x=="1"},{i for i,x in enumerate(b) if x=="1"}) for p,m,a,b in parse(raw)}
def fits(n,d,M):
    for p,(m,a,b) in M.items():
        if d%p:
            if n*pow(d,-1,m)%m not in a:return False
        elif d*pow(n,-1,m)%m not in b:return False
    return True
def group_payload(keys,M,by,fby):
    # The existing vector binary accepts an optional simple-pole flag.
    # When v_p(r)=-1, reduction modulo p² is determined by the leading
    # two coefficient polynomials and the first ordinate derivative.
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"regconf"))
    from four_mark_batch import simple_pole
    lines=[]
    for line in encode(M).splitlines():
        p=int(line.split()[0])
        if M[p][0]==p:
            possible=any(by[k][p][2] and simple_pole(fby[k],1,p) for k in keys)
            line+=" "+str(int(bool(possible)))
        lines.append(line)
    payload="\n".join(lines)+"\n" 
    return payload
def run(key):
    directory=ROOT/key
    if (directory/'result.json').exists():
        previous=json.loads((directory/'result.json').read_text())
        skipped={k for k,v in previous['factors'].items() if v.get('method')=='ledger exclusion'}
        if not skipped or skipped<=ledger_exclusions(key).keys():return previous
    row=tuple(map(int,key.split(",")));data=build(key);rr,X,D=make_chart();ch,n,d,fs=make(row,X,D)
    assert list(ch)==list(data["choice"]) and [[str(f) for f in side] for side in fs]==data["systems"]
    blocks=tuples(row)[1]
    fby={k:fmpq_mpoly(s,R) for k,s in data["forms"].items()}
    assert fby
    from four_low_geometry import run as classify
    geometry=classify(key)
    results={}
    def skip_excluded(keys):
        proofs=ledger_exclusions(key)
        for ident in keys:
            if ident in proofs:
                results[ident]=dict(method='ledger exclusion',proofs=proofs[ident],pairs=[],vertical=[],stats={})
        return [ident for ident in keys if ident not in proofs]
    group=[];by={};edge_forms=None
    existing_mask=next((directory/(k+'.mask') for k in fby if (directory/(k+'.mask')).exists()),None)
    last=max(decode_mask(existing_mask.read_text())) if existing_mask else 397
    for k in skip_excluded(fby):
        f=fby[k]
        dk,dr=map(int,f.degrees())
        if 'projection_certificate' in geometry[k]:
            results[k]=dict(height=H,degree=[dk,dr],method='all-height rank-zero projection',pairs=[],vertical=[],stats={})
            continue
        if dk==0:
            coeff=f.to_dict()
            roots=ratroots(fmpq_poly([coeff.get((0,j),0) for j in range(dr+1)]))
            assert not roots,("rational vertical component",key,k,roots)
            results[k]=dict(height=H,degree=[dk,dr],rational_projected_roots=[],pairs=[],vertical=[],stats={})
            continue
        certificate=geometry[k]
        if "exceptional" in certificate and not certificate["exceptional"]["hits"]:
            assert all(p["guard"] for p in certificate["generic_h"])
            results[k]=dict(height=H,degree=[dk,dr],method="all-height guard and exceptional fibres",
                            pairs=[],vertical=[],stats={})
            continue
        maskfile=directory/(k+".mask")
        if maskfile.exists():M=decode_mask(maskfile.read_text())
        else:
            if edge_forms is None:
                from four_projective_edges import edge_classes
                edge_forms=edge_classes(X,D,n,d)
            M=factor_mask(f,fs,blocks,edge_forms,last);maskfile.write_text(encode(M))
        by[k]=M
        for i,(keys,N) in enumerate(group):
            merged=union(N,M)
            if estimate(merged)<120000:
                group[i]=(keys+[k],merged);break
        else:group.append(([k],M))
    traces=[];hits=[]
    searched_groups=[]
    for planned,M in group:
        keys=skip_excluded(planned)
        if not keys:continue
        if keys!=planned:
            M=by[keys[0]]
            for k in keys[1:]:M=union(M,by[k])
        i=len(searched_groups);searched_groups.append(keys)
        maskfile=directory/f"group{i}.mask";out=directory/f"group{i}.fractions"
        payload=group_payload(keys,M,by,fby)
        if not out.exists() or not maskfile.exists() or maskfile.read_text()!=payload:
            out.unlink(missing_ok=True)
            maskfile.write_text(payload);tmp=out.with_suffix(".tmp")
            with tmp.open("w") as stream:
                subprocess.run(["./four_vector_sieve",str(H),str(H),str(maskfile)],check=True,stdout=stream)
            tmp.replace(out)
        allfrac=[tuple(map(int,line.split())) for line in out.read_text().splitlines()]
        for k in keys:
            keep="\n".join(f"{n} {q}" for n,q in allfrac if fits(n,q,by[k]))
            ans=factor_fibres(fby[k],H,max(by[k]),keep);assert not ans["vertical"]
            results[k]=ans
    pairs={tuple(z) for rec in results.values() for z in rec["pairs"]}
    for r,k in sorted(pairs):
        tr=decode(row,Fraction(r),Fraction(k),(ch,n,d,fs,X,D))
        traces.append(dict(r=r,k=k,h=tr))
        hits.extend(v for v in tr if v.get("ordinary") and v["squares"]==21 and v["marks"])
    report=dict(row=key,height=H,groups=searched_groups,factors=results,pairs=sorted(pairs),trace=traces,hits=hits)
    (directory/"result.json").write_text(json.dumps(report,indent=1))
    print(key,"sieved",len(results),"factors",len(pairs),"pairs",len(hits),"ordinary septuples",flush=True)
    return report
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--row");parser.add_argument("--work",action="store_true");parser.add_argument("--limit",type=int,default=30)
    parser.add_argument("--roster",type=Path)
    a=parser.parse_args()
    roster=a.roster
    key=a.row or claim(a.limit,roster=set(json.loads(roster.read_text())) if roster else None)
    while key:
        with row_search_lock(key):
            result=run(key)
            publish(key)
        if not a.work or result["hits"]:break
        os.execv(sys.executable,[sys.executable,__file__,"--work","--limit",str(a.limit),*(["--roster",str(roster)] if roster else [])])
if __name__=="__main__":main()

