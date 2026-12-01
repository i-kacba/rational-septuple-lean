"""Signed DKMS projection with one distinguished exterior and its two Vieta siblings."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import json,sys
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,fmpq_mpoly
from four_piezas_plane import ABC,atom,ALL_MARKS,equations
from four_dkms_symmetric import elementary,primitive
from four_height import R,tag,ratroots,root
from four_low_queue import ROOT,ledger_exclusions,join
from four_factored_resultant import factored_resultant
from four_decode import regular

C=fmpq_mpoly_ctx.get(('w','d','U','r'))
T=fmpq_mpoly_ctx.get(('d','U','r'))
def drop(f):
    assert f.degrees()[0]<=0
    return T.from_dict({ij[1:]:v for ij,v in f.to_dict().items()})

def symmetric_spare_options(row):
    _,core,_,_=atom(ALL_MARKS[315])
    extra=sorted({tuple(sorted((*b,7))) if len(b)==4 else b for kind,b in equations(row) if kind=='R'}-core)
    from four_pool_regconf_lifts import reg
    options={i:j for i,j in reg.seventh_options(core,extra) if len({1,2,3}-set(extra[i]))==1}
    return extra,options

@lru_cache(maxsize=1)
def source(key):
    row=tuple(map(int,key.split(',')))
    extra,options=symmetric_spare_options(row)
    from four_pool_regconf_lifts import reg
    # The four shared entries are two exteriors and two base entries.
    # Choose the third exterior as d, so the forced spare is symmetric in its siblings.
    def cost(i):
        ds={1,2,3}-set(extra[i])
        pair={1,2,3}-ds
        return sum(len(pair&set(g))==1 for g in extra)
    first=min(options,key=lambda i:(cost(i),i)) if options else None
    if first is None:
        distinguished=min((1,2,3),key=lambda j:sum(len(({1,2,3}-{j})&set(g))==1 for g in extra))
    else:distinguished,=({1,2,3}-set(extra[first]))
    siblings={1,2,3}-{distinguished}
    w,d,U,r=C.gens()
    B=(r+1)**2;p=r*r*U-1;q=U-1;z=r*r*U-B
    a,b,c=p*q*B,p*z,q*z;D=p*q*z*B
    known={4:a,5:b,6:c,distinguished:d}
    X=[0,d,0,0,a,b,c,0]
    L,M,N=ABC((0,1,4,5,6),X,D)
    L,M,N=primitive([L,M,N],[D,L])
    guard=[('scale',D),('zero r',r),('r equals one',r-1),('r equals minus one',r+1),('zero U',U),('parent leading coefficient',L),('sibling zero',N),('sibling collision',M*M-4*L*N),('zero sibling edge',N+L*D)]
    for i,x in known.items():
        guard.extend([(f'zero entry {i}',x),(f'collision with {i}',L*x*x+M*x+N),(f'zero edge to {i}',L*D*D-M*D*x+N*x*x)])
    for (i,x),(j,y) in combinations(known.items(),2):
        guard.extend([(f'collision {i},{j}',x-y),(f'zero edge {i},{j}',D+x*y)])
    def abc(block):
        inds=set(block)-{0,7}
        vs=[known[i] for i in sorted(inds-siblings)]
        cross=inds&siblings
        initial=[L,-M,N] if len(cross)==2 else [C.constant(1)]
        if len(cross)==1:
            if first is not None or cross=={min(siblings)}:vs.append(w)
            else:initial=[L,-M-L*w]
        e=elementary(initial,vs)
        e0,e1,e2,e3,e4,e5=(e+[C.constant(0)]*6)[:6]
        if 7 in block:
            return D*e0**2,-2*D*e0*e1-4*e0*e3,D*e1**2-4*e0*(D**2*e0+D*e2+e4)
        A=D**2*e0-e4;H=D**2*e1-e5
        return A*A,2*A*H-4*D**3*e0*(D*e1+e3),H*H-4*D**3*e0*(D**2*e0+D*e2+e4)
    E=L*w*w+M*w+N
    conditions=[]
    if first is None:
        num=den=None
        active=[]
        for block in extra:
            abc0=abc(block)
            if 0 not in block:conditions.append(abc0[2])
            else:active.append(primitive(abc0,[v for _,v in guard]))
        for (a0,b0,c0),(a1,b1,c1) in combinations(active,2):
            conditions.append((a0*c1-a1*c0)**2-(a0*b1-a1*b0)*(b0*c1-b1*c0))
        for (a,b,c),(e,f,g),(h,i,j) in combinations(active,3):
            conditions.append(a*(f*j-g*i)-b*(e*j-g*h)+c*(e*i-f*h))
        conditions.sort(key=lambda f:(sum(f.degrees()),len(f.coeffs())))
    else:
        A,H,K=abc(extra[first]);s=known[options[first]]
        assert not (A*s*s+H*s+K)
        num,den=-A*s-H,A
        g=num.gcd(den);num,den=num//g,den//g
        guard.extend([('spare zero',num),('spare denominator',den),
                      ('spare sibling collision',L*num**2+M*num*den+N*den**2),
                      ('zero spare sibling edge',L*(D*den)**2-M*D*den*num+N*num**2)])
        for i,x in known.items():
            guard.extend([(f'spare equals {i}',num-den*x),(f'zero spare edge to {i}',D*den+num*x)])
        for i,block in enumerate(extra):
            if i==first:continue
            A,H,K=abc(block)
            if 0 not in block:f=K
            elif i in options:
                v=known[options[i]]
                assert not (A*v*v+H*v+K)%E
                f=A*(num+v*den)+H*den
            else:f=A*num**2+H*num*den+K*den**2
            conditions.append(f)
    sides=[]
    for f in conditions:
        if not f:continue
        keep=set()
        for h,_ in f.factor()[1]:
            if any(not v%h for _,v in guard):continue
            if h.degrees()[0]>0:
                factors=reg.embedded_resultant_factors(E,h,'w')
                assert factors is not None
            else:factors=[(h,1)]
            for g,_ in factors:
                if all(v%g for _,v in guard):keep.add(str(drop(g)))
        side=[fmpq_mpoly(s,T) for s in sorted(keep)]
        if not side or any(g in prior for g in side for prior in sides):continue
        sides.append(side)
        if len(sides)==2:break
    assert len(sides)==2
    print(key,'source degrees',[[g.degrees() for g in side] for side in sides],flush=True)
    return (distinguished,known,drop(D),list(map(drop,(L,M,N))),drop(num) if num is not None else None,drop(den) if den is not None else None,sides,[(n,drop(g)) for n,g in guard])
def shared_resultant(row,folder,choice,systems):
    import fcntl
    from four_interpolated_resultant import interpolate
    locks=ROOT/'dkms-resultant-locks';locks.mkdir(exist_ok=True)
    with (locks/(folder.name+'.lock')).open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        path=folder/'model.json';expected=[[str(f) for f in side] for side in systems]
        cached=[*sorted(ROOT.glob('*/'+folder.name+'/model.json'))]
        cached.extend(sorted(Path('../regconf/four_mark_batch').glob('*/symmetric/'+folder.name+'/model.json')))
        for source_path in [path,*cached]:
            if not source_path.exists():continue
            record=json.loads(source_path.read_text())
            if record['systems']!=expected:continue
            if source_path!=path:
                record.update(row=row,choice=choice,reused_from=str(source_path))
                tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(record));tmp.replace(path)
            return record
        return interpolate(row,folder,choice,systems)

def build(key,directory=None,interpolate_pairs=None):
    directory=ROOT/key if directory is None else directory
    directory.mkdir(parents=True,exist_ok=True)
    path=directory/'dkms_model.json'
    if path.exists():return json.loads(path.read_text())
    dist,_,_,_,num,_,fs,_=source(key);forms={};pairs={}
    plane=fmpq_mpoly_ctx.get(('U','r'))
    for i,f in enumerate(fs[0]):
        for j,g in enumerate(fs[1]):
            print(key,'projecting',i,j,f.degrees(),g.degrees(),flush=True)
            if not f.degrees()[0] and not g.degrees()[0]:
                fac=[(plane.from_dict({ex[1:]:v for ex,v in f.to_dict().items()}),1)]
            elif interpolate_pairs or (interpolate_pairs is None and f.degrees()[0]*g.degrees()[0]>=72):
                ctx=fmpq_mpoly_ctx.get(('h','k','r'))
                folder=path.parent/('dkms-pair-'+tag(str(f)+'\n'+str(g)))
                folder.mkdir(exist_ok=True)
                rec=shared_resultant(key,folder,['symmetric',dist,i,j],[[ctx.from_dict(h.to_dict())] for h in (f,g)])
                counts=dict(rec['removed_multiplicities'])
                counts.update({s:rec['pairs'][k][0][2] for k,s in rec['forms'].items()})
                fac=[(fmpq_mpoly(s.replace('k','U'),plane),n) for s,n in counts.items()]
            else:fac=factored_resultant(f,g,'d')
            assert fac is not None
            for v,n in fac:
                k=tag(str(v));forms[k]=str(v);pairs.setdefault(k,[]).append([i,j,n])
    model=dict(row=key,chart='DKMS symmetric '+('forced spare' if num is not None else 'quadratic spare'),distinguished=dist,variables=['U','r'],forms=forms,pairs=pairs,systems=[[str(f) for f in side] for side in fs])
    tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(model));tmp.replace(path)
    print(key,'plane factors',len(forms),flush=True)
    return model

def subpoly(f,r,u):
    v=f.subs({'U':fmpq(u.numerator,u.denominator),'r':fmpq(r.numerator,r.denominator)})
    cf=v.to_dict()
    return fmpq_poly([cf.get((i,0,0),0) for i in range(int(v.degrees()[0])+1)])

class UnrestrictedFibre(ValueError):
    pass

def decode(key,r,u):
    if r in (-1,0,1) or not root(u):return []
    dist,known,D,lmn,num,den,fs,_=source(key)
    scale=root(Fraction(str(subpoly(D,r,u)[0])))
    if not scale:return []
    A,B=[prod((subpoly(f,r,u) for f in side),start=fmpq_poly([1])) for side in fs]
    fibre=A.gcd(B)
    if not fibre:raise UnrestrictedFibre('unrestricted exterior on rational fibre')
    roots=ratroots(fibre);tr=[]
    row=tuple(map(int,key.split(',')))
    for d in roots:
        def at(f):return Fraction(str(subpoly(f,r,u)(fmpq(d.numerator,d.denominator))))
        l,m,n=map(at,lmn);divisor=at(den) if den is not None else 1
        if not (l and divisor):continue
        delta=root(m*m-4*l*n)
        if delta is None:continue
        ys=[(-m+delta)/(2*l),(-m-delta)/(2*l)]
        for y,z in sorted({tuple(ys),tuple(reversed(ys))}):
            vals=[Fraction(0)]*7
            for i,f in known.items():vals[i]=at(drop(f))
            i,j=sorted({1,2,3}-{dist});vals[i],vals[j]=y,z
            vals=[v/scale for v in vals]
            if num is not None:spares=[at(num)/divisor/scale]
            else:
                gcd=None
                for _,inds in equations(row):
                    if 0 not in inds:continue
                    base=[vals[t] for t in inds if t]
                    c,y1,ym=[regular([*base,s]) for s in (0,1,-1)]
                    lin=(y1-ym)/2
                    poly=fmpq_poly([fmpq(v.numerator,v.denominator) for v in (c,lin,y1-lin-c)])
                    gcd=poly if gcd is None else gcd.gcd(poly)
                if not gcd:raise UnrestrictedFibre('unrestricted spare on rational fibre')
                spares=ratroots(gcd)
            for spare in spares:
                vals[0]=spare
                edges=[1+i*j for i,j in combinations(vals,2)]
                marks=all(regular([vals[i] for i in ids])==0 for _,ids in equations(row))
                tr.append(dict(r=str(r),U=str(u),d=str(d),entries=list(map(str,vals)),marks=marks,squares=sum(root(v) is not None for v in edges),ordinary=bool(all(vals) and len(set(vals))==7 and all(edges))))
    return tr

if __name__=='__main__':
    key=sys.argv[1]
    if key.startswith('0,'):
        from four_low_model import build as piezas_model
        from four_low_batch import run
        from four_low_queue import publish,row_search_lock
        if sys.argv[2]=='model':piezas_model(key)
        else:
            with row_search_lock(key):
                run(key);publish(key)
    elif sys.argv[2]=='model':build(key)
    else:
        from four_expensive_dkms_search import search
        from four_low_queue import row_search_lock
        with row_search_lock(key):search(key)

