"""Check the frozen Piezas cohort against original modular witnesses and raw resultants."""
from pathlib import Path
import json
from flint import fmpq_mpoly_ctx,fmpq_mpoly
from four_height import R
from four_low_queue import ROOT
from exceptional_marks import ALL_MARKS,IDS
from superpositions import permutations_to_seed,transform

H=fmpq_mpoly_ctx.get(('h','k','r'))
C=fmpq_mpoly_ctx.get(('h','k'))
def check(key,raw):
    p=ROOT/key;path=p/'model.json';m=json.loads(path.read_text())
    fs=[[fmpq_mpoly(s,H) for s in side] for side in m['systems']]
    plane={i:fmpq_mpoly(s,R) for i,s in m['forms'].items()}
    guards=[fmpq_mpoly(s,R) for s in m.get('removed_plane_guards',[])]
    row=tuple(map(int,key.split(',')));mod=[]
    for pp,(xs,ids) in raw['primes'].items():
        pp=int(pp);marks=[ALL_MARKS[i] for i in ids]
        perm=next(perm for perm in permutations_to_seed(marks[0]) if sorted(IDS[transform(t,perm)] for t in marks)==list(row))
        _,e,f,a,b,c,d=[xs[perm.index(i)] for i in range(7)]
        P=a*b%pp;Q=c*d%pp;M=P*Q%pp
        if M==1 or (1+a*c)%pp==0 or not a:continue
        r=(1+2*P+M)*pow(M-1,-1,pp)%pp;k=c*pow(a,-1,pp)%pp
        h=k*(M-1)*a*(e-f)*pow(2*(1+a*c),-1,pp)%pp
        if r in (0,1,pp-1) or (2*r-1)%pp==0:continue
        assert all(any(int(q(h,k,r))%pp==0 for q in side) for side in fs)
        factors=[j for j,q in plane.items() if not int(q(k,r))%pp]
        assert factors or any(not int(q(k,r))%pp for q in guards)
        mod.append([pp,k,r,h,factors])
    assert mod
    for i,side in enumerate(fs[0]):
        for j,other in enumerate(fs[1]):
            done=0
            for y in (3,-2,5,-3,7,-5):
                def at(f):return C.from_dict({ij[:2]:v for ij,v in f.subs({'r':y}).to_dict().items()})
                a,b=at(side),at(other)
                if a.degrees()[0]!=side.degrees()[0] or b.degrees()[0]!=other.degrees()[0]:continue
                q=a.resultant(b,'h')
                if not q:continue
                for k,ls in m['pairs'].items():
                    for ii,jj,n in ls:
                        if (ii,jj)!=(i,j):continue
                        f=plane[k].subs({'r':y});g=C.from_dict({(0,ij[0]):v for ij,v in f.to_dict().items()})
                        assert g
                        q,rem=divmod(q,g**n);assert not rem
                for f in guards:
                    g=C.from_dict({(0,ij[0]):v for ij,v in f.subs({'r':y}).to_dict().items()})
                    if not g or g.is_constant():continue
                    while not q%g:q=q//g
                assert q.is_constant(),(key,i,j,y)
                done+=1
                if done==2:break
            assert done==2
    print(key,len(mod),'modular witnesses, two projected polynomial fibres per pair',flush=True)
    (p/'piezas_check.json').write_text(json.dumps(mod))
def main():
    raw={','.join(map(str,v['key'])):v for file in ('exceptional_four_local.json','exceptional_multi_local.json') for v in json.load(open(file))}
    for key in json.loads((ROOT/'expensive_order.json').read_text()):
        p=ROOT/key
        if key.startswith('0,') and (p/'model.json').exists() and not (p/'piezas_check.json').exists():check(key,raw[key])
if __name__=='__main__':main()

