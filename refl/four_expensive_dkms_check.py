"""Independently recover original finite-field witnesses and replay two exact resultant fibres."""
from itertools import product
from pathlib import Path
import json,sys
from flint import fmpq_mpoly_ctx,fmpq_mpoly
from four_expensive_mixed import build,source
from four_expensive_dkms_search import projective_board
from four_decode import equations
from four_low_queue import ROOT
from exceptional_marks import ALL_MARKS,IDS
from superpositions import permutations_to_seed,transform
from four_height import R

def check(key):
    model=build(key);dist,known,D,lmn,n,d,fs,guards=source(key)
    plane={k:fmpq_mpoly(s.replace('U','k'),R) for k,s in model['forms'].items()}
    row=tuple(map(int,key.split(',')));marks=[b for _,b in equations(row)]
    raw=json.load(open('exceptional_four_local.json'))+json.load(open('exceptional_multi_local.json'))
    samples=next(v['primes'] for v in raw if v['key']==list(row))
    modchecks=[]
    for pp,(xs,mark_ids) in samples.items():
        p=int(pp);sq={i*i%p:i for i in range(p)}
        actual=[ALL_MARKS[i] for i in mark_ids]
        perm=next(perm for seed in actual if seed[0]=='D' for perm in permutations_to_seed(seed)
                  if sorted(IDS[transform(m,perm)] for m in actual)==list(row))
        coords=[xs[perm.index(i)] for i in range(7)];a,b,c=coords[4:];u,v,z=[(1+t)%p for t in (a*b,a*c,b*c)]
        rs=sq[u*pow(v,-1,p)%p]
        candidates=[]
        for r in {rs,(-rs)%p}:
            if r in (0,1,p-1) or r*r*v%p!=(1+r)**2*z%p:continue
            scale=(1+r)**2*a*b*c%p;t=coords[dist]*scale%p;at=(t,v,r)
            assert all(any(int(f(*at))%p==0 for f in side) for side in fs)
            if n is not None:assert (int(n(*at))-coords[0]*scale*int(d(*at)))%p==0
            assert projective_board(r,v,t,p,sq,dist,marks)
            ids=[k for k,f in plane.items() if not int(f(v,r))%p];assert ids
            candidates.append([r,ids])
        assert candidates
        modchecks.append([p,v,candidates])
    ctx=fmpq_mpoly_ctx.get(('d','U'))
    for i,side in enumerate(fs[0]):
        for j,other in enumerate(fs[1]):
            done=0
            for y in (3,-2,5,-3,7,-5):
                def at(f):
                    return ctx.from_dict({ij[:2]:v for ij,v in f.subs({'r':y}).to_dict().items()})
                a,b=at(side),at(other)
                if a.degrees()[0]!=side.degrees()[0] or b.degrees()[0]!=other.degrees()[0]:continue
                q=a.resultant(b,'d')
                if not q:continue
                for k,ls in model['pairs'].items():
                    for ii,jj,e in ls:
                        if (i,j)!=(ii,jj):continue
                        f=plane[k].subs({'r':y})
                        g=ctx.from_dict({(0,ij[0]):v for ij,v in f.to_dict().items()})
                        assert g
                        q,rem=divmod(q,g**e);assert not rem
                assert q.is_constant()
                done+=1
                if done==2:break
            assert done==2
    print(key,len(modchecks),'original marked residues and two complete U-polynomial resultant fibres per pair',flush=True)
    (ROOT/key/'dkms_check.json').write_text(json.dumps(modchecks))
def check_search(key):
    from fractions import Fraction
    from four_dkms_sieve import mp_roots
    from four_expensive_mixed import decode
    from four_height import root
    from four_low_batch import H,decode_mask,fits
    from four_low_batch_replay import group_input
    from four_low_queue import ledger_exclusions
    directory=ROOT/key
    model=json.loads((directory/'dkms_model.json').read_text())
    result=json.loads((directory/'dkms_result.json').read_text())
    witnesses=json.loads((directory/'dkms_check.json').read_text())
    assert result['row']==key and result['factors'].keys()==model['forms'].keys()
    hits=[];n=0
    for ident,rec in result['factors'].items():
        assert rec==json.loads((directory/(ident+'.dkms.json')).read_text())
        if rec['method']=='ledger exclusion':
            assert set(map(tuple,rec['proofs']))<=set(ledger_exclusions(key)[ident])
        if 'height' in rec:
            assert rec['height']==H
            f=fmpq_mpoly(model['forms'][ident].replace('U','k'),R)
            plain,blocked=group_input((directory/(ident+'.dkms.mask')).read_text())
            mask=decode_mask(plain)
            for p,u,projections in witnesses:
                if p in mask and mask[p][0]==p:
                    for r,ids in projections:
                        if ident in ids:assert r in mask[p][1],(key,ident,p,r,u)
            rs=[Fraction(*map(int,l.split())) for l in (directory/(ident+'.dkms.fractions')).read_text().splitlines()]
            assert len(rs)==len(set(rs))==rec['projective_survivors']
            for r in rs:
                a,b=r.as_integer_ratio()
                assert max(abs(a),b)<=H and fits(a,b,mask) and all(b%p or b%(p*p)==0 for p in blocked)
            pairs=[(r,u) for r in rs if r not in (-1,0,1) for u in mp_roots(f,r) if root(u)]
            assert rec['pairs']==[list(map(str,pair)) for pair in pairs]
            assert rec['trace']==[v for r,u in pairs for v in decode(key,r,u)]
            n+=len(pairs)
        hits.extend(v for v in rec.get('trace',[]) if v['ordinary'] and v['marks'] and v['squares']==21)
    assert hits==result['hits']
    print(key,n,'rational fibres replayed,',len(hits),'ordinary septuples',flush=True)

if __name__=='__main__':
    if sys.argv[1:2]==['--search']:
        for key in sys.argv[2:]:check_search(key)
    else:
        for key in sys.argv[1:]:check(key)

