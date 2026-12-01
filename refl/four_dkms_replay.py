"""Replay the symmetric DKMS projection on rational cores, marked residues and exact lift traces."""
import json
from itertools import permutations
from four_dkms_sieve import *
from four_low_batch import decode_mask,fits
from four_low_batch_replay import group_input,check_box

def main():
    m=build();recs=json.loads((DIR/'dkms_result.json').read_text())['factors']
    polys={k:fmpq_mpoly(s.replace('U','k'),R) for k,s in m['forms'].items()}
    k,r=R.gens();guard=k*r*(r-1)*(r+1)*(k-1)*(r*r*k-1)*(r*r*k-(1+r)**2)
    skipped={k for k,v in recs.items() if v['method']=='ledger exclusion'}
    exclusions=ledger_exclusions(ROW)
    assert all(set(map(tuple,recs[k]['proofs']))<=set(exclusions[k]) for k in skipped)
    global_proofs=sibling_exclusions(m,polys,guard,skipped)
    ctx,D,board,S,V,W,Fs=system()
    count=0
    for kind,core,zs in json.load(open('four_dyadic_seeds.json')):
        if kind!='D':continue
        d,e,f,a,b,c=map(Fraction,core);u,v,z=1+a*b,1+a*c,1+b*c
        cand=root(u/v)
        assert cand and root(u) and root(v) and root(z)
        rr=[t for t in (cand,-cand) if t!=-1 and t*t*v/(1+t)**2==z]
        assert len(rr)==1
        t=rr[0];scale=(1+t)**2*a*b*c
        qs=tuple(fmpq(*i.as_integer_ratio()) for i in [d*scale,v,t])
        val=lambda x:Fraction(str(x(*qs)))
        assert val(D)==scale**2 and [val(x)/scale for x in board]==[d,a,b,c]
        L,M,N=map(val,S)
        assert L and L*(e+f)*scale==-M and L*e*f*scale**2==N
        count+=1
    print(count,'rational DKMS cores recovered with both exterior siblings')
    rs=next(v['primes'] for v in json.load(open('exceptional_four_local.json')) if v['key']==list(ROW_IDS))
    ms={key:decode_mask(group_input((DIR/(key+'.dkms.mask')).read_text())[0]) for key,rec in recs.items() if 'height' in rec}
    eq=[inds for typ,inds in equations(ROW_IDS)];by_factor={}
    for pp,(xs,mark_ids) in rs.items():
        p=int(pp);sq={i*i%p:i for i in range(p)};matched=False
        for perm in permutations(xs):
            if any(regp([perm[i] for i in inds],p) for inds in eq):continue
            w,d,e,f,a,b,c=perm;u,v,z=(1+a*b)%p,(1+a*c)%p,(1+b*c)%p
            t0=sq[u*pow(v,-1,p)%p]
            for t in (t0,-t0%p):
                if t in (0,p-1,1) or t*t*v%p!=(1+t)**2*z%p:continue
                scale=(1+t)**2*a*b*c%p;at=(d*scale%p,v,t)
                assert valid_mod(t,v,at[0],p,sq)
                assert all(any(not int(g(*at))%p for g in side) for side in Fs)
                which=[key for key,poly in polys.items() if not int(poly(v,t))%p and key not in global_proofs and guard%poly]
                assert which
                if len(which)==1:by_factor.setdefault(which[0],dict(p=p,U=v,r=t,x=list(perm)))
                for key in which:
                    if key in ms and p in ms[key]:assert t in ms[key][p][1]
                matched=True;break
            if matched:break
        assert matched,pp
    print(len(rs),'ordinary original-equation modular samples recovered; isolated factors',by_factor)
    for key,rec in recs.items():
        if key in global_proofs:assert rec['all_height']==global_proofs[key]
        if 'height' not in rec:continue
        raw=(DIR/(key+'.dkms.mask')).read_text();check_box(raw)
        nums=[Fraction(*map(int,l.split())) for l in (DIR/(key+'.dkms.fractions')).read_text().splitlines()]
        assert len(nums)==len(set(nums))==rec['projective_survivors']
        assert all(max(abs(u.numerator),u.denominator)<=H and fits(u.numerator,u.denominator,ms[key]) for u in nums)
        pairs=[[str(t),str(u)] for t in nums if t not in (-1,0,1) for u in mp_roots(polys[key],t)]
        assert pairs==rec['pairs']
        assert [x for t,u in pairs for x in decode(Fraction(t),Fraction(u))]==rec['trace']
    print('all 11 plane factors reconciled; signed-r bound',H,'all-height sibling exclusions',sorted(global_proofs))
if __name__=="__main__":main()
