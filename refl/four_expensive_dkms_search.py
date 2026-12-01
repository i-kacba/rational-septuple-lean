"""All-height guard checks and an exact signed-r search on the symmetric DKMS chart."""
import json,subprocess
from fractions import Fraction
from itertools import combinations
from functools import partial
from flint import fmpq
from four_expensive_mixed import build,decode,source
from four_dkms_sieve import mask,mp_roots
from four_height import R,root,fmpq_mpoly,ratroots,fmpq_poly
from four_low_exceptions import pol
from four_low_physical import factor_proof,coeffs
from four_low_batch import H,decode_mask,estimate,group_payload,union,fits
from four_low_batch_replay import simple_lift,check_box,group_input
from four_branch import regular as mod_regular
from four_genus import get_genus
from four_genus_bound import high_genus_bound
from four_low_queue import ROOT,ledger_exclusions,join
from four_decode import equations

def projective_board(r,u,d,p,squares,dist,marks):
    if p in (r,u,d) or r in (0,1,p-1):return True
    b=(1+r)**2%p;x=(r*r*u-1)%p;y=(u-1)%p;z=(r*r*u-b)%p
    D=x*y*z*b%p
    if not D:return True
    if D not in squares:return False
    inv=pow(squares[D],-1,p)
    xs=[0]*7
    xs[dist],xs[4],xs[5],xs[6]=[v*inv%p for v in (d,x*y*b,x*z,y*z)]
    def co(vals):
        c,h,j=[mod_regular([*vals,s],p) for s in (0,1,-1)]
        m=(h-j)*((p+1)//2)%p
        return (h-c-m)%p,m,c
    fixed=[xs[i] for i in (dist,4,5,6)]
    if any((1+a*b)%p not in squares for a,b in combinations(fixed,2)):return False
    A,M,N=co(fixed)
    if not A:return True
    delta=squares.get((M*M-4*A*N)%p)
    if delta is None:return False
    e,f=[(-M+i)*pow(2*A,-1,p)%p for i in (delta,-delta)]
    i,j=sorted({1,2,3}-{dist})
    for xs[i],xs[j] in ((e,f),(f,e)):
        if any((1+a*b)%p not in squares for a,b in combinations(xs[1:],2)):continue
        if any(mod_regular([xs[t] for t in s],p) for s in marks if 0 not in s):continue
        active=[co([xs[t] for t in s if t]) for s in marks if 0 in s]
        if all(a==0 for a,b,c in active):return True
        a,b,c=next(v for v in active if v[0])
        delta=squares.get((b*b-4*a*c)%p)
        if delta is None:continue
        for sign in (-1,1):
            t=(-b+sign*delta)*pow(2*a,-1,p)%p
            if all((a*t*t+b*t+c)%p==0 for a,b,c in active) and all((1+t*v)%p in squares for v in xs[1:]):return True
    return False

def projection_genus(ident,f):
    from four_pool_genus import abs_witness
    s=str(f);original=s.replace('k','U')
    for saved in ROOT.glob('*/'+ident+'.dkms.json'):
        rec=json.loads(saved.read_text());g=rec.get('genus',{})
        if g.get('abs_certificate') and json.loads(saved.with_name('dkms_model.json').read_text())['forms'].get(ident)==original:
            return g
    g=high_genus_bound(s) or get_genus(s)
    g['abs_certificate']=g['abs_certificate'] or abs_witness(s)
    return g

def search(key,publish=True):
    directory=ROOT/key;model=build(key)
    dist,_,_,_,_,_,fs,guards=source(key)
    by={k:fmpq_mpoly(s.replace('U','k'),R) for k,s in model['forms'].items()}
    k,r=R.gens();guard=k*r*(r-1)*(r+1)*(2*r+1)*(r+2)*(k-1)*(r*r*k-1)*(r*r*k-(1+r)**2)
    marks=[s for _,s in equations(tuple(map(int,key.split(','))))]
    validator=partial(projective_board,dist=dist,marks=marks)
    records={};hits=[];pending={}
    def store(ident,rec):
        (directory/(ident+'.dkms.json')).write_text(json.dumps(rec,indent=1))
        records[ident]=rec
        hits.extend(t for t in rec.get('trace',[]) if t['ordinary'] and t['marks'] and t['squares']==21)
        print(key,ident,rec['method'],flush=True)
    for ident,f in by.items():
        dest=directory/(ident+'.dkms.json')
        if dest.exists():
            rec=json.loads(dest.read_text())
            if rec['method']!='ledger exclusion' or ident in ledger_exclusions(key):
                records[ident]=rec;hits.extend(t for t in rec.get('trace',[]) if t['ordinary'] and t['marks'] and t['squares']==21);continue
        if ident in ledger_exclusions(key):
            rec=dict(method='ledger exclusion',proofs=ledger_exclusions(key)[ident])
        elif not guard%f:rec=dict(method='ordinary chart guard')
        elif min(f.degrees())==0:
            along=int(f.degrees()[0]==0);roots=ratroots(pol(f,along))
            if along==0:roots=[v for v in roots if root(v) and v!=1]
            if not roots:rec=dict(method='no admissible rational constant',genus=dict(low=0,high=0,exact=True))
            else:rec=dict(genus=dict(low=0,high=0,exact=True))
        else:
            rec=dict(genus=projection_genus(ident,f))
        if 'method' not in rec and rec['genus']['low']<=3:
            proof=factor_proof(f,fs,guards,model['pairs'][ident]);rec['generic_d']=proof
            if all(t['guard'] for t in proof):
                others=[v for k,v in by.items() if k!=ident]
                others += [min((v for v in coeffs(h) if v and v%f),key=lambda v:len(v.coeffs())) for h in fs[0]]
                rs=set()
                for v in others:
                    res=f.resultant(v,'k');assert res
                    rs.update(ratroots(pol(res,1)))
                tr=[t for r0 in sorted(rs) if r0 not in (-1,0,1) for u0 in mp_roots(f,r0) if root(u0) for t in decode(key,r0,u0)]
                rec.update(candidate_r=sorted(map(str,rs)),trace=tr)
                if not any(t['ordinary'] and t['marks'] and t['squares']==21 for t in tr):
                    rec['method']='generic guard and exceptional fibres'
        if 'method' not in rec:
            path=directory/(ident+'.dkms.mask')
            if not path.exists():
                raw=mask(f,fs,validator);lines=[]
                for l in raw.splitlines():
                    a=l.split();p=int(a[0])
                    lines.append(l+(' '+str(int(a[1][-1]=='1' and bool(simple_lift(f,p)))) if len(a)==2 else ''))
                raw='\n'.join(lines)+'\n';check_box(raw);path.write_text(raw)
            pending[ident]=rec
        else:store(ident,rec)
    masks={};blocked={};groups=[]
    for ident in pending:
        raw=(directory/(ident+'.dkms.mask')).read_text();plain,blocked[ident]=group_input(raw)
        M=masks[ident]=decode_mask(plain)
        if (directory/(ident+'.dkms.fractions')).exists():continue
        for i,(ids,N) in enumerate(groups):
            merged=union(N,M)
            if estimate(merged)<120000:
                groups[i]=(ids+[ident],merged);break
        else:groups.append(([ident],M))
    for i,(planned,_) in enumerate(groups):
        proofs=ledger_exclusions(key)
        ids=[j for j in planned if j not in proofs]
        if not ids:continue
        M=masks[ids[0]]
        for j in ids[1:]:M=union(M,masks[j])
        payload=group_payload(ids,M,masks,by)
        path=directory/f'signed-group{i}.mask';out=directory/f'signed-group{i}.fractions'
        if not path.exists() or path.read_text()!=payload or not out.exists():
            path.write_text(payload);tmp=out.with_suffix('.tmp')
            with tmp.open('w') as stream:subprocess.run(['./four_vector_sieve',str(H),str(H),str(path)],check=True,stdout=stream)
            tmp.replace(out)
        rs=[tuple(map(int,l.split())) for l in out.read_text().splitlines()]
        for j in ids:
            dest=directory/(j+'.dkms.fractions');tmp=dest.with_suffix('.tmp')
            tmp.write_text(''.join(f'{a} {b}\n' for a,b in rs if all(b%p or b%(p*p)==0 for p in blocked[j]) and fits(a,b,masks[j])))
            tmp.replace(dest)
    for ident,rec in pending.items():
        if ident in ledger_exclusions(key):
            store(ident,dict(method='ledger exclusion',proofs=ledger_exclusions(key)[ident]));continue
        fracs=directory/(ident+'.dkms.fractions');f=by[ident]
        rs=[Fraction(*map(int,l.split())) for l in fracs.read_text().splitlines()]
        pairs=[(r0,u0) for r0 in rs if r0 not in (-1,0,1) for u0 in mp_roots(f,r0) if root(u0)]
        tr=[t for r0,u0 in pairs for t in decode(key,r0,u0)]
        rec.update(method='finite signed ratio',height=H,projective_survivors=len(rs),pairs=[list(map(str,v)) for v in pairs],trace=tr)
        store(ident,rec)
    out=directory/'dkms_result.json'
    tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(row=key,factors=records,hits=hits),indent=1));tmp.replace(out)
    if publish:publish_result(key)

def publish_result(key):
    out=ROOT/key/'dkms_result.json'
    result=json.loads(out.read_text());assert result['row']==key
    records,hits=result['factors'],result['hits']
    def record(rows):
        v=next(r for r in rows if r['family']=='four marks' and r['key']==key)
        assert v['claimed_by']=='refl'
        bounded=sum('height' in item for item in records.values())
        v['projection_search']=f'DKMS symmetric signed ratio, {bounded} of {len(records)} factors sieved through H(r)<=1000000, remaining factors excluded at every height, {len(hits)} ordinary septuples'
        v['search_status']=('searched(' if bounded or hits else 'excluded_all_heights(')+v['projection_search']+')'
        if str(out) not in v['source']:v['source']+='; '+str(out)
        return True
    join(record)

