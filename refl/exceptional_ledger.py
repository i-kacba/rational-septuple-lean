"""Join per-orbit certificates, local branches and supplied rational controls into a TSV."""
from exceptional_infinity import *
from exceptional_marks import Q
from superpositions_weak import grad_regular,regular
from itertools import product,combinations
from math import prod
from csv import DictReader, DictWriter
from pathlib import Path
from collections import Counter
D=Path('.')
read=lambda n:json.loads((D/n).read_text())
def two_possible(r):
    sets=[set(ALL_MARKS[i][1]) for i in r['implied']];I=any(all(set(orb)<=b for b in sets) for orb in F[2])
    nested=any(len(a)==4 and len(b)==5 and a<b for a in sets for b in sets)
    N=False
    if not nested:
        for bottom in product(*F[2]):
            E=graph(r['implied'],bottom)
            if E and any(all(z[i]!=z[j] for i,j in E) for z in product((0,1),repeat=4)):N=True
    return I or N
def val(x,p):
    if not x:return 10000
    x=Q(x);n=0;z=abs(x.numerator);d=x.denominator
    while z%p==0:z//=p;n+=1
    while d%p==0:d//=p;n-=1
    return n
def rat_square_local(x,p):
    if not x:return True
    e=val(x,p);u=x/Q(p)**e;m=8 if p==2 else p;res=u.numerator*pow(u.denominator,-1,m)%m
    return e%2==0 and (res==1 if p==2 else pow(res,(p-1)//2,p)==1)
def certified_padic():
    out=set()
    for l in Path('exceptional_padic.log').read_text().splitlines():
        i,j,h,p,t,k,w,g,*xx=map(int,l.split());xs=[Q(t)];der=[]
        for a in map(Q,xx):xs.extend([a,(t-a)/(1+t*a)]);der.append(-Q(1+t*t)/(1+t*a)**2)
        J=[]
        for idx in (i,j,h):
            B=ALL_MARKS[idx][1];assert val(regular([xs[z] for z in B]),p)>=k
            G=grad_regular(xs,B);J.append([G[1+2*b]+G[2+2*b]*der[b] for b in range(3)])
        det=sum(J[0][i]*(J[1][(i+1)%3]*J[2][(i+2)%3]-J[1][(i+2)%3]*J[2][(i+1)%3]) for i in range(3));assert val(det,p)==w and k>2*w
        maxv=max(val(a,p) for a in [*xs,*(a-b for a,b in combinations(xs,2)),*(1+a*b for a,b in combinations(xs,2))]);assert maxv==g and g<k-w and rat_square_local(Q(1+t*t),p)
        out.add(((i,j,h),p))
    return out
def main():
    mirror=read('exceptional_jet_rows.json');real=read('exceptional_real.json');local=certified_padic();weak=read('exceptional_small_primes.json');unit=(560,610,613);cycle=(560,569,576);out=[];small=(2,3,5,7,11,13,17,19,23,29,31,37,41)
    def base(kind,key,c):
        row=dict(family=kind,key=','.join(map(str,key)),D='1 nominal',C_inc=c,R='?',odd_smooth='',genus='undetermined',point='no ordinary rational point known',source='');row.update({f'Q_{p}':'?' for p in small});return row
    for r in mirror:
        if r['Cinc']>1:continue
        k=tuple(r['key']);row=base('mirror+3',k,r['Cinc']);pr=sorted(map(int,r['primes']));row['odd_smooth']=','.join(map(str,pr))
        if pr:row['D']='1 on smooth branch'
        everywhere=r.get('smooth_boundary') or k==unit
        if everywhere:
            row['R']='yes';row.update({f'Q_{p}':'yes' for p in small});row['source']='rational boundary, all completions'
            row['point']='rational boundary place; no ordinary rational point known'
        else:
            if row['key'] in real:row['R']='yes'
            for p in small:
                if p in pr or (k,p) in local or row['key'] in weak.get(str(p),{}):row[f'Q_{p}']='yes'
            if not two_possible(r):row['Q_2']='no';row['point']='no ordinary rational point (dyadic obstruction)'
        if k==cycle:row['genus']='18 plane; 65 physical; 129 strong-root chart';row['point']+='; height(x)<=20000 checked'
        row['point']+='; 820 anchored fibres solved'
        out.append(row)
    four=read('exceptional_four_local.json')+read('exceptional_multi_local.json');points=read('exceptional_seed_rows.json');strong=read('exceptional_strong_seeds.json');lookup={tuple(r['key']):r for r in four}
    for r in points:lookup.setdefault(tuple(r['ids']),dict(key=r['ids'],C=r['C'],primes={}))
    for r in strong:lookup.setdefault(tuple(r['key']),dict(key=r['key'],C=r['C'],primes={}))
    real_four=read('exceptional_four_real.json')
    padic_four=read('exceptional_four_small.json')
    dyadic=read('four_local_cert_2.json'); places=read('four_boundary_places.json'); empty=read('four_empty.json')
    ranking=read('four_rank_search.json') if Path('four_rank_search.json').exists() else {}
    for k,r in sorted(lookup.items()):
        row=base('four marks',k,r['C']);pr=sorted(map(int,r['primes']));row['odd_smooth']=','.join(map(str,pr));row['D']='1 on smooth branch' if pr else '1 nominal'
        if row['key'] in real_four:
            row['R']='yes';row['D']='1 on smooth branch'
        weak_primes=[int(p) for p,found in padic_four.items() if row['key'] in found]
        if weak_primes:
            pr=sorted(set(pr+weak_primes));row['odd_smooth']=','.join(map(str,pr));row['D']='1 on smooth branch'
        for p in small:
            if p in pr:row[f'Q_{p}']='yes'
        for a in points:
            if tuple(a['ids'])!=k:continue
            if a['kind']=='near':
                v=list(map(Q,a['point']));q=1+v[5]*v[6];row['R']='yes';row['D']='1 at near seed';row['source']='near #43';row['point']='20/21 base point; no ordinary septuple on the signed Paper 72 chart (Paper 82)';row['genus']='3 base, 23 last-root cover on component of #43'
                for p in small:
                    if rat_square_local(q,p):row[f'Q_{p}']='yes'
            else:row['source']='rational zero-entry seed, pinned'
        if any(tuple(a['key'])==k for a in strong):row['source']+='; repeated strong entry'
        key=row['key']
        if key in empty:
            B,ends=empty[key][0];row.update(D='ordinary locus empty',R='no',genus='empty',point='no ordinary point in characteristic zero',local_status='obstructed at 2',source=f'regular four {B} has two nonzero regular fifths {ends}; FourLocalGeometry')
            row.update({f'Q_{p}':'no' for p in small})
        if key in dyadic:
            cert=dyadic[key];row.update(D='1 on smooth branch',Q_2='yes',local_status='undecided',dyadic_precision=f"n={cert['n']}, e={cert['e']}");row['source']+='; direct original-equation Hensel certificate'
        if key in places:
            row.update(R='yes',local_status='soluble at every place',point='rational boundary place; no ordinary rational point known');row.update({f'Q_{p}':'yes' for p in small});row['source']+='; rational boundary branch, four_boundary_places.json'
        if key in ranking:
            z=ranking[key];row['genus']=z['genus'];row['projection_search']=z['search']
        row['source']=row['source'].lstrip('; ')
        if k==(315,405,567,579):row['D']='-1 nominal; repeated-entry boundary only observed'
        out.append(row)
    from four_local_update import conclusions,apply
    sources,new_places=conclusions()
    for row in out:apply(row,sources,new_places)
    ledger=Path('exceptional_loci.tsv')
    fields=['family','key','D','C_inc','R',*(f'Q_{p}' for p in small),'odd_smooth','genus','point','source','local_status','dyadic_precision','projection_search']
    from four_low_queue import ledger_lock
    with ledger_lock():
        if ledger.exists():
            with ledger.open() as f:
                reader=DictReader(f,delimiter='\t');extra=[c for c in reader.fieldnames if c not in fields];old={(r['family'],r['key']):r for r in reader}
            for row in out:
                prior=old.get((row['family'],row['key']),{});row.update({c:prior.get(c,'') for c in extra})
                if prior.get('claimed_by')=='refl' and row['family']=='four marks':
                    from four_low_queue import restore_result
                    restore_result(row)
                if prior.get('claimed_by') not in ('','refl',None):
                    for c in ['genus','projection_search']:
                        if prior.get(c) not in ('','undetermined',None) and not prior[c].endswith('(multihomogeneous bound only)'):row[c]=prior[c]
            fields+=extra
        if 'excluded_components' not in fields:fields.append('excluded_components')
        tmp=ledger.with_suffix('.tmp');
        with tmp.open('w') as f:
            writer=DictWriter(f,fieldnames=fields,delimiter='\t');writer.writeheader();writer.writerows(out)
        tmp.replace(ledger)
    print(Counter((s['family'],s['C_inc'],s['Q_2'],s['Q_3'],s['R']) for s in out));print('four C0 unique',sum(s['family']=='four marks' and s['C_inc']==0 for s in out),'four rows',len(lookup))
if __name__=='__main__':main()
