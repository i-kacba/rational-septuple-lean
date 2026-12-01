"""Reconcile the 342-row census against individual saved factors, proofs and rational lifts."""
import argparse,csv,json
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from four_height import EXCLUDED,R,load_rows,tag,fmpq_mpoly,ratroots,fmpq_poly,root,area_bound
from four_low_queue import ROOT,component_exclusions
from four_pool_genus import forms
from four_pool_regconf_lifts import replay_stage, DEST
from flint import fmpq_mpoly_ctx
from four_decode import equations,regular,pieces

REG=Path('../regconf/four_mark_batch')
PIEZ='Piezas (k,r)'
DKMS='DKMS (U,r)'
PARTIAL_KEYS=('0,565,577,606','315,316,560,579','315,567,580,606','315,567,582,606')
def read(p):return json.loads(Path(p).read_text())
def optional(p):return read(p) if Path(p).exists() else {}
def tsv(path,columns,lines):
    tmp=Path(path).with_suffix('.tsv.tmp')
    with tmp.open('w',newline='') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(columns);writer.writerows(lines)
    tmp.replace(path)
def collect():
    rows={r['key']:r for r in csv.DictReader(open('exceptional_loci.tsv'),delimiter='\t') if r['family']=='four marks' and r['C_inc']=='0' and r['local_status']=='soluble at every place'}
    assert len(rows)==342
    exclusions={key:component_exclusions(row) for key,row in rows.items()}
    prym_maps=read('../disproof/four_mark_598.json')
    rank_zero_lines=optional(ROOT/'dkms_rank_zero_lines.json').get('factors',{})
    dkms_curve=next(f for i,f in enumerate(forms(read(REG/'315,560,567,568'/'model.json'))) if i==6)
    assert tag(str(dkms_curve))=='9b6e965798c845ad'
    plane={};models=defaultdict(list);points=defaultdict(set);allg=optional('four_pool_genera.json')
    completed_refl=set()
    old=load_rows();guards=optional('four_pool_guards.json')
    reg_lifts=optional('four_pool_regconf_lifts.json');pending_replay=[]
    def factor(row,chart,f,src,g=None):
        normalized=tag(str(f))
        key=(row,chart,tag(str(f).replace("k","U")) if chart==DKMS else normalized)
        v=plane.setdefault(key,dict(degree=list(map(int,f.degrees())),bounds=set(),closed=set(),attempts=set(),source=set(),g=None))
        v['source'].add(str(src))
        line_proof=rank_zero_lines.get(key[2],{})
        if line_proof and (chart==DKMS and str(f).replace('k','U')==line_proof['form'] or chart=='DKMS (v,u)' and str(f)==line_proof['form']):
            v['closed'].add('refl: rank-zero DKMS square-class quotient Y^2=X^3+4X')
            v['source'].update(('four_dkms_rank_zero_lines.py',str(ROOT/'dkms_rank_zero_lines.json')))
        for method,ref in exclusions[row].get(key[2],()):
            author = 'refl' if ref.startswith('four_') else 'disproof'
            v['closed'].add(author+': '+method)
            v['source'].update(('exceptional_loci.tsv',ref))
        if chart==PIEZ and normalized in prym_maps:
            v['closed'].add('disproof: H27 598 rank-zero Prym and exceptional fibres')
            v['source'].update(('../disproof/four_mark_598.json','../disproof/four_mark_598.py','../disproof/REPORT.md'))
        if chart=='DKMS (v,u)' and f==dkms_curve:
            v['closed'].add('disproof: rank-one genus-two quotient and 7-adic Chabauty')
            v['source'].update(('../disproof/four_mark_ranks.py','../lean/Disproof/FourMarkDKMS.lean','../disproof/REPORT.md'))
        if chart==PIEZ and normalized=='a14f69d834d85649':
            v['closed'].add('refl: rank-zero quotient, 18 boundary points');v['source'].add('four_torsion_cover.json')
        if chart==PIEZ:
            from four_piezas_equal_products import VERTICAL,RECIPROCAL,proofs
            if normalized=='7f50c6f961db02eb':
                ref=ROOT/'0,576,578,596'/'shared_596.json'
                proof=read(ref)
                assert proof['factor']==normalized and proof['ordinary']==0
                assert str(f)==read(ref.with_name('model.json'))['forms'][normalized]
                for pt in proof['residual_pairs']:
                    r0,k0=Fraction(pt['r']),Fraction(pt['k'])
                    assert (r0*r0-1)*k0==(2*r0-1)/(r0-1)**2
                v['closed'].add('refl + disproof: paired-divisor classification, 14 boundary points')
                v['source'].add(str(ref))
            if str(f) in (VERTICAL,RECIPROCAL):
                v['closed'].add('refl: '+proofs()[str(f)]['reason']);v['source'].add('four_piezas_equal_products.py')
                val=0 if str(f)==VERTICAL else 1;g=dict(low=val,high=val)
        if min(f.degrees())==0:
            v['g']=(0,0)
        elif g is None:g=allg.get(normalized)
        if g is not None:
            pair=(int(g['low']),int(g['high']))
            if normalized in allg:
                a=allg[normalized]
                pair=(max(pair[0],int(a['low'])),min(pair[1],int(a['high'])))
                assert pair[0]<=pair[1],(key,pair)
            if not v['g']:v['g']=pair
            else:
                lo,hi=v['g'];v['g']=max(lo,pair[0]),min(hi,pair[1])
                assert v['g'][0]<=v['g'][1],(key,v['g'])
        elif not v['g']:v['g']=(0,int(area_bound(f)))
        return key,v
    def add_tuple(row,entries,source):
        xs=tuple(map(Fraction,entries));eq=equations(tuple(map(int,row.split(','))))
        assert len(xs)==7 and all(root(1+x*y) is not None for x,y in combinations(xs,2))
        assert all((regular([xs[t] for t in items]) if kind=="R" else pieces(xs,items))==0 for kind,items in eq),(row,xs)
        points[xs].add((row,str(source)))
    direct=defaultdict(lambda:defaultdict(set))
    for f in ('four_low_exceptions.json','four_other_exceptions.json'):
        for row,values in read(f).items():
            for k,v in values.items():
                assert not v['hits'];direct[row][k].add(f)
    decoded=read('four_decode_1000000.json')['rows']
    origin_planes={row:str(p) for p in Path('.').glob('four_plane_None_*.json') for row in read(p)}
    for row,m in old.items():
        req=set();src='four_decode_1000000.json'
        for deg,s in m['factors']:
            f=fmpq_mpoly(s,R);key=tag(s)
            k,v=factor(row,PIEZ,f,src,optional(Path('four_genera')/(key+'.json')) or None);req.add(k)
            v['source'].add(origin_planes[row])
            if s in EXCLUDED:v['closed'].add('refl: chart guard')
            else:
                assert key in decoded[row]['factors']
                sf=Path('four_sieve_1000000_251',key+'.json');assert read(sf)['height']==10**6
                v['bounds'].add(('r',10**6,'refl'));v['source'].add(str(sf))
                if key in direct[row]:
                    v['closed'].add('refl: generic guard and exceptional fibres');v['source'].update(direct[row][key])
        models[row].append(req)
        for t in decoded[row]['trace']:
            if t['marks'] and t['squares']==21:add_tuple(row,t['x'],src)
    for path in ROOT.glob('*/model.json'):
        row=path.parent.name
        if row not in rows:continue
        d=path.parent;m=read(path);geometry=optional(d/'geometry.json');result=optional(d/'result.json');req=set()
        if result:completed_refl.add(row)
        for s in guards.get(row,m.get('removed_plane_guards',[])):
            k,v=factor(row,PIEZ,fmpq_mpoly(s,R),path);v['closed'].add('refl: chart guard');req.add(k)
        for ident,s in m['forms'].items():
            g=geometry.get(ident,{});k,v=factor(row,PIEZ,fmpq_mpoly(s,R),path,g.get('genus'));req.add(k)
            if g.get('excluded'):
                v['closed'].add('refl: no rational projection')
            if 'exceptional' in g and not g['exceptional']['hits']:
                v['closed'].add('refl: generic guard and exceptional fibres')
                for t in g['exceptional']['screened']:
                    for h in t['trace']:
                        if h.get('marks') and h['squares']==21:add_tuple(row,h['entries'],d/'geometry.json')
            if g:v['source'].add(str(d/'geometry.json'))
            if result:
                srec=result['factors'][ident];v['source'].add(str(d/'result.json'))
                if 'stats' in srec and 'method' not in srec and 'rational_projected_roots' not in srec:
                    assert srec['height']==10**6 and not srec['vertical'];v['bounds'].add(('r',10**6,'refl'))
        models[row].append(req)
        for t in result.get('trace',[]):
            for h in t['h']:
                if h.get('marks') and h['squares']==21:add_tuple(row,h['entries'],d/'result.json')
    for path in ROOT.glob('*/dkms_model.json'):
        m=read(path);row=m['row'];req=set();result=optional(path.with_name('dkms_result.json'))
        if result:completed_refl.add(row)
        for ident,s in m['forms'].items():
            f=fmpq_mpoly(s.replace('U','k'),R);rec=result.get('factors',{}).get(ident) or optional(path.with_name(ident+'.dkms.json'))
            k,v=factor(row,DKMS,f,path,rec.get('genus'));req.add(k)
            if rec:
                v['source'].add(str(path.with_name(ident+'.dkms.json')))
                if 'height' in rec:v['bounds'].add(('r',rec['height'],'refl'))
                if rec['method']=='ordinary chart guard':v['closed'].add('refl: chart guard')
                if rec['method']=='no admissible rational constant':v['closed'].add('refl: no admissible rational constant')
                if rec['method']=='generic guard and exceptional fibres':v['closed'].add('refl: generic guard and exceptional fibres')
                if rec.get('all_height'):v['closed'].add('refl: forced other fifth and finite intersections')
                for h in [*rec.get('trace',[]),*rec.get('all_height',{}).get('trace',[])]:
                    if h['marks'] and h['squares']==21:add_tuple(row,h['entries'],path.with_name(ident+'.dkms.json'))
        models[row].append(req)
    for p in REG.glob('*/model.json'):
        row=p.parent.name
        if row not in rows:continue
        m=read(p);req=set();list_result=optional(p.with_name('result.json'));chart=PIEZ if m['chart'].startswith('piezas') else DKMS if m['chart']=='dkms-ratio' else 'DKMS (v,u)'
        if m['factors'] is None:continue
        k,r=R.gens()
        gp=[k,k-1,r,r-1]
        if chart==PIEZ:gp.extend([r+1,2*r-1,1+(r*r-1)*k,(r-1)**2*k+2*r-1,(r*r-1)*(r-1)**2*k-(2*r-1),1+2*(r*r-1)*k,(r-1)**2*k+2*(2*r-1)])
        elif chart==DKMS:
            gp.extend([r+1,r*r*k-1,r*r*k-(1+r)**2])
            if m.get('core')=='symmetric':gp.extend([2*r+1,r+2])
        else:gp.append(k-r)
        for i,f in enumerate(forms(m)):
            key,v=factor(row,chart,f,str(p)+'#'+str(i));req.add(key)
            stage=list_result[i] if isinstance(list_result,list) else optional(p.with_name(str(i)+'.json'))
            proof=reg_lifts.get(row,{}).get(str(i),{})
            if proof.get('stamp')!=tag(m['factors'][i]+' '+json.dumps(stage,sort_keys=True)):proof={}
            if any(not q%f for q in gp):
                v['closed'].add('regconf: chart guard' if stage.get('guarded') else 'refl: regconf chart guard')
            elif stage.get('guarded'):raise ValueError((row,i,'unmatched guard'))
            elif min(f.degrees())==0:
                coeff=f.to_dict();d=max(f.degrees());jj=0 if f.degrees()[0]>0 else 1
                roots=ratroots(fmpq_poly([coeff.get((j,0) if jj==0 else (0,j),0) for j in range(d+1)]))
                if not roots or (chart=='DKMS (v,u)' or chart==DKMS and jj==0) and all(not root(q) for q in roots):
                    v['closed'].add('refl: no rational admissible projection on regconf factor');v['source'].add('four_pool_inventory.py')
            if stage:
                source=p.with_name('result.json') if isinstance(list_result,list) else p.with_name(str(i)+'.json')
                v['source'].add(str(source)+'#'+str(i))
            if 'projection' in stage:
                if not proof and (stage['points'] or stage.get('guard_norm_fibre') or stage.get('method')=='exact exceptional-factor elimination'):
                    raw_poly=fmpq_mpoly(m['factors'][i],fmpq_mpoly_ctx.get(tuple(m['variables'])))
                    proof=replay_stage(m,i,raw_poly,stage,p)
                    reg_lifts.setdefault(row,{})[str(i)]=proof
                    tmp=DEST.with_suffix('.tmp');tmp.write_text(json.dumps(reg_lifts));tmp.replace(DEST)
                b=(stage['projection'],stage['height'],'regconf')
                if stage['unresolved']:v['attempts'].add(str(b)+'; '+str(stage['unresolved']))
                else:v['bounds'].add(b)
                for t in (*stage['septuples'],*stage.get('degenerate_hits',[])):add_tuple(row,t['values'],source)
                if proof:
                    for t in proof['tuples']:add_tuple(row,t['values'],'four_pool_regconf_lifts.json')
                    if proof['all_height']:
                        v['closed'].add('regconf + refl: exact exceptional elimination and unbounded replay')
                        v['source'].add('four_pool_regconf_lifts.json')
                elif stage['points']:pending_replay.append((row,i))
        models[row].append(req)
    rank_file=ROOT/'expensive_elliptic.json'
    for row,entries in optional(rank_file).items():
        for ident,proof in entries.items():
            rec=plane[(row,DKMS if row.startswith('315,') else PIEZ,ident)]
            rec['source'].add(str(rank_file))
            if proof.get('excluded'):
                rec['closed'].add('refl: rank-zero Jacobian, exhaustive torsion and singular fibres')
            else:
                a,b=proof['rank_bounds']
                rec['attempts'].add(f'elliptic Jacobian rank {a}..{b}, torsion order {proof["torsion"]}')
            for h in proof.get('trace',[]):
                if h.get('marks') and h['squares']==21:add_tuple(row,h['entries'],rank_file)
    abscissa_path=ROOT/'dkms_genus_two_abscissa.json'
    abscissa=optional(abscissa_path)
    for row,proof in abscissa.get('rows',{}).items():
        rec=plane[(row,DKMS,proof['factor'])]
        rec['bounds'].add(('a',abscissa['height'],'refl'));rec['source'].add(str(abscissa_path))
        for h in proof['trace']:
            if h['marks'] and h['squares']==21:add_tuple(row,h['entries'],abscissa_path)
    conic_path=ROOT/'315,579,595,596'/'conic_elliptic_lifts.json'
    conic=optional(conic_path)
    if conic:
        rec=plane[(conic['row'],DKMS,conic['factor'])]
        rec['bounds'].add(('s',conic['height'],'refl'));rec['source'].add(str(conic_path))
        rec['attempts'].add('rank-one elliptic square-ordinate cover; s=(Ur^2-3r^2-3r-1)/(r(2r+1))')
        for h in conic['trace']:
            if h['marks'] and h['squares']==21:add_tuple(conic['row'],h['entries'],conic_path)
    row='315,561,596,597'
    descent_file=ROOT/row/'quartic_descent.json'
    if descent_file.exists():
        rec=plane[(row,DKMS,'488a6d82a178117c')]
        descent=read(descent_file);cover=read(descent_file.with_name('rank_one_spare.json'))
        rank=descent_file.with_name('class_rank.json')
        chab=descent_file.with_name('class_chabauty.json')
        if rank.exists() and chab.exists():
            assert all(v['rank_upper']==1 for v in read(rank).values())
            assert all(v['annihilator_at_centre'] for v in read(chab).values())
            rec['closed'].add('refl: genus-two twists and 5-adic Chabauty')
            rec['source'].update(map(str,(rank,chab,descent_file.with_name('class_multiples.json'))))
        else:
            rec['attempts'].add(f'full cover genus {cover["genus"]}, {len(descent["open_classes"])} square-class vectors remain after quartic descent')
        rec['source'].update(str(descent_file.with_name(f)) for f in ('quartic_descent.json','rank_one_multiples.json','rank_one_spare.json'))
    # Four unowned partial rows had an earlier eliminant. Every ordinary
    # lift also lies on our complete signed-r model, even on an earlier
    # extraneous component. The three DKMS models have an additional native
    # signed-square sweep in the old u coordinate.
    for row in PARTIAL_KEYS:
        directory=ROOT/row;is_dkms=row.startswith('315,');prefix='dkms_' if is_dkms else ''
        final=directory/(prefix+'result.json');rec=optional(final);model=optional(directory/(prefix+'model.json'))
        extra=optional(directory/'partial_u.json') if is_dkms else {}
        if extra:
            assert extra['height']==10**6 and extra['coordinate']=='u=r^2*U' and extra['row']==row
            for t in extra['trace']+[q for proof in extra['low_components'].values() for q in proof['trace']]:
                if t['marks'] and t['squares']==21:add_tuple(row,t['entries'],directory/'partial_u.json')
        for (key,chart,ident),v in plane.items():
            if key!=row or chart!=('DKMS (v,u)' if is_dkms else PIEZ):continue
            proof=extra.get('low_components',{}).get(ident,{})
            if proof.get('excluded'):
                v['closed'].add('refl: signed-chart intersections, all rational exceptional fibres')
                v['source'].add(str(directory/'partial_u.json'))
            if not v['closed'] and extra:
                v['bounds'].add(('u',extra['height'],'refl'));v['source'].add(str(directory/'partial_u.json'))
            if not v['closed'] and rec and (is_dkms or ident not in model['forms']):
                assert rec['factors'].keys()==model['forms'].keys()
                v['bounds'].add(('r',10**6,'refl'));v['source'].add(str(final))
                v['attempts'].add('row-wide signed-r bound through the independently certified refl eliminant')
    state={}
    for row,record in rows.items():
        ms=models[row]
        if any(all(plane[k]['closed'] for k in m) for m in ms):state[row]='excluded at all heights'
        elif any(all(plane[k]['closed'] or plane[k]['bounds'] for k in m) for m in ms):state[row]='covered at the factor bounds'
        elif any(plane[k]['bounds'] or plane[k]['attempts'] for m in ms for k in m):state[row]='partial factor coverage'
        elif ms:state[row]='plane model without a completed bound'
        else:state[row]='no certified plane factorization'
    lines=[];nex=Counter();nh=Counter();nc=Counter();credits=Counter()
    for row in sorted(rows):
        ids=sorted(set().union(*models[row])) if models[row] else []
        if not ids:
            until=rows[row].get('search_status','')
            files=['exceptional_loci.tsv',*[str(p) for p in (REG/row/'failure.json',REG/row/'model.json') if p.exists()]]
            lines.append([row,state[row],rows[row]['claimed_by'],'','','','unknown','row open, factors unknown','','',until or 'no model recorded', ' | '.join(files)])
        for key in ids:
            _,chart,ident=key;v=plane[key];g=v['g'];degree=v['degree'];gen=str(g[0]) if g[0]==g[1] else f'{g[0]}..{g[1]}'
            if not min(degree) and max(degree)>1:gen+=' per geometric line'
            closed=' | '.join(sorted(v['closed']))
            status='excluded at all heights' if closed else 'open'
            bs=' | '.join(f'H({a})<={b} ({owner})' for a,b,owner in sorted(v['bounds']))
            lines.append([row,state[row],rows[row]['claimed_by'],chart,ident,'x'.join(map(str,degree)),gen,status,bs,closed,' | '.join(sorted(v['attempts'])), ' | '.join(sorted(v['source']))])
            if closed:
                authors={a for why in v['closed'] for a in why.split(':',1)[0].split(' + ')}
                credits[' + '.join(sorted(authors))]+=1
                if all('chart guard' in c for c in v['closed']):nex['chart guard']+=1
                else:nex['other all-height proof']+=1
            else:
                nex['open']+=1
                nc['exact genus' if g[0]==g[1] else 'genus interval']+=1
            for b in sorted({(x,y) for x,y,z in v['bounds']}):nh[b]+=1
    for line in lines:line.append(rows[line[0]].get('excluded_components',''))
    table=[];flat=[];ordpoints=0
    for xs,hits in sorted(points.items()):
        keys=sorted({row for row,src in hits});zero=0 in xs;repeat=len(set(xs))!=7
        ordinary=bool(not zero and not repeat and all(1+x*y for x,y in combinations(xs,2)) and any(all(kind!='P' or prod(xs[t] for t in sum(items,()))!=1 for kind,items in equations(tuple(map(int,key.split(','))))) for key in keys))
        ordpoints+=ordinary
        row_reasons=defaultdict(set)
        for row,ref in sorted(hits):
            reasons=[f'x{i}=0' for i,x in enumerate(xs) if not x]
            reasons.extend(f'x{i}=x{j}' for i,j in combinations(range(7),2) if xs[i]==xs[j])
            reasons.extend(f'1+x{i}*x{j}=0' for i,j in combinations(range(7),2) if 1+xs[i]*xs[j]==0)
            for kind,items in equations(tuple(map(int,row.split(',')))):
                if kind=='P' and prod(xs[t] for t in sum(items,()))==1:reasons.append(f'Piezas product one on {items}')
            flat.append([row,*map(str,xs),int(zero),int(repeat),str(ref),' | '.join(reasons) or 'ordinary'])
            for reason in reasons:row_reasons[reason].add(row)
        labels=[reason+((' ('+', '.join(sorted(which))+')') if len(which)<len(keys) else '') for reason,which in row_reasons.items()]
        table.append('| '+', '.join(map(str,xs))+' | '+' · '.join('`'+r+'`' for r in keys)+' | '+'<br>'.join(labels or ['ordinary'])+' |')
    stats=dict(rows=dict(Counter(state.values())),factors=len(plane),factor_status=dict(nex),exclusion_credits=dict(credits),unclaimed=sum(not r['claimed_by'] for r in rows.values()),open_genus=dict(nc),bounds=[[*k,v] for k,v in sorted(nh.items())],
        missing_reasons=dict(Counter(rows[r].get('search_status') or 'no status recorded' for r in state if state[r]=='no certified plane factorization')),ordered_tuples=len(points),ordinary_tuples=ordpoints,containing_zero=sum(0 in t for t in points),repeated=sum(len(set(t))<7 for t in points),both_degeneracies=sum(0 in t and len(set(t))<7 for t in points),distinct_nonzero=sum(0 not in t and len(set(t))==7 for t in points),pending_regconf_pair_replays=pending_replay)
    return stats,table,lines,flat,sorted(completed_refl)

def main():
    options=argparse.ArgumentParser()
    mode=options.add_mutually_exclusive_group()
    mode.add_argument('--report',action='store_true')
    mode.add_argument('--collect',type=Path,metavar='JSON',help='save the computed inventory for publication on the ledger host')
    mode.add_argument('--publish',type=Path,metavar='JSON',help='publish both TSVs and the report from a computed inventory')
    args=options.parse_args()
    data=read(args.publish) if args.publish else collect()
    stats,table,lines,flat,completed_refl=data
    if args.collect:
        tmp=args.collect.with_suffix('.tmp')
        tmp.write_text(json.dumps(data))
        tmp.replace(args.collect)
    else:
        tsv('four_pool_factors.tsv',['row','row_coverage','current_owner','projection_chart','factor_id','bidegree','plane_genus','ordinary_rational_status','completed_search','all_height_credit_and_reason','unresolved_or_last_attempt','sources','excluded_components'],lines)
        tsv('four_pool_tuples.tsv',['row',*(f'x{i}' for i in range(7)),'contains_zero','repeats','source','degeneracy_reason'],flat)
        if args.report or args.publish:
            update_report(stats,table,lines,set(completed_refl))
    print(json.dumps(stats,indent=2))

def report_rows(lines):
    by_chart=defaultdict(list)
    for entry in lines:by_chart[(entry[0],entry[3])].append(entry)
    out=['<details>','<summary>All 342 rows, with every identified factor</summary>','',
        'Each factor ID matches the TSV. The height is the completed projection bound on the factors that follow it. An empty bound is written as “no bounded search”. The exclusion column names the proof authors. The open column gives the geometric genus or its certified interval.','',
        '| Row | Row coverage | Projection chart | Factors excluded at every height | Open factors and plane genera | `excluded_components` from the ledger |','|---|---|---|---|---|---|']
    for (row,chart),entries in sorted(by_chart.items()):
        raw=entries[0][-1]
        ledger_cell='<br>'.join('`'+part.replace('|','\\|')+'`' for part in raw.split(';') if part.strip()) or '—'
        if not chart:
            out.append(f'| `{row}` | {entries[0][1]} | — | — | Unknown factors and genera. `{entries[0][10]}` | {ledger_cell} |')
            continue
        groups=[defaultdict(list),defaultdict(list)]
        for rec in entries:
            ident,genus,_,height,reason=rec[4],rec[6],rec[7],rec[8],rec[9]
            bounds=height.split(' | ') if height else ['no bounded search']
            label=', '.join(bounds)
            if reason:
                authors=sorted({a for why in reason.split(' | ') for a in why.split(':',1)[0].split(' + ')})
                groups[0][(', '.join(authors),label)].append(f'`{ident}`')
            else:groups[1][(f'g={genus}',label)].append(f'`{ident}`')
        def cell(entries):
            return '<br>'.join(f'{a}, {b} — '+', '.join(ids) for (a,b),ids in sorted(entries.items())) or '—'
        out.append(f'| `{row}` | {entries[0][1]} | {chart} | {cell(groups[0])} | {cell(groups[1])} | {ledger_cell} |')
    return '\n'.join([*out,'','</details>'])

def update_report(stats,table,lines,completed_refl):
    from datetime import datetime,timezone
    t=stats;s=t['rows'];e=t['factor_status']
    date=datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')
    missing=', '.join(f'{n} labeled `{label}`' for label,n in sorted(t['missing_reasons'].items()))
    missing_note=(' Their saved statuses are '+missing+'.') if missing else ''
    projection=', '.join(f'{n} at $H({a})\\le {h}$' for a,h,n in t['bounds'])
    by_credit=', '.join(f'{authors} ({n})' for authors,n in sorted(t['exclusion_credits'].items()))
    nlines=sum('rank-zero DKMS square-class quotient' in v[9] for v in lines)
    conic=optional(ROOT/'315,579,595,596'/'conic_elliptic_lifts.json')
    conic_note=(rf'On `315,579,595,596`, the rational projection `6d49aa9aa78341fc` is parametrized by $r=2/(s^2-2)$. The square condition on $U$ gives $y^2=s^4+2s^3+2s^2+4s+4$, an elliptic curve of rank one. The additional search through $H(s)\le10^6$ found {len(conic["points"])} affine rational points, {len(conic["pairs"])} distinct DKMS fibres and {len(conic["trace"])} decoded tuples. The exceptional fibre $r=-1/2$ has zero scale. [Rank, points and fibres](four_low_batch/315,579,595,596/conic_elliptic_lifts.json) · [Parametrization and replay](four_dkms_conic_lifts.py)' if conic else '')
    partial=s.get('partial factor coverage',0)+s.get('plane model without a completed bound',0)
    whole=s.get('excluded at all heights',0)
    bounded_rows=s.get('covered at the factor bounds',0)
    unmodeled=s.get('no certified plane factorization',0)
    assert bounded_rows+whole+partial+unmodeled==342
    genus_note=' Unfactored rows have unknown genus.' if unmodeled else ''
    height_note=('An all-height certificate can have an empty bound. Every open incidence has a completed bound in its stated coordinate.'
                 if all(v[8] for v in lines if v[7]=='open') else 'Each incomplete factor lists its last attempt separately from its completed height bounds.')
    complete_label='Final four-mark census' if not (partial or unmodeled) else 'Four-mark census in progress'
    row_table='\n'.join(['| Row coverage | Rows |','|---|---:|',
        f'| Searched through the recorded bounds | {bounded_rows} |',
        *([f'| Entire row excluded at every height | {whole} |'] if whole else []),
        f'| Partially searched | {partial} |', f'| Without a certified decomposition | {unmodeled} |',
        '| **Total** | **342** |'])
    text=f"""<!-- pool-census-start -->
#### All 342 locally soluble four-mark rows

**{complete_label}.** The table covers the 342 locally soluble four-mark rows as of {date}. The ten locally obstructed rows lie outside this pool. The computations and arithmetic certificates are unformalized.{missing_note} [All rows, factors, genera, heights, proof credits and source records](four_pool_factors.tsv) · [Inventory replay](four_pool_inventory.py)

{row_table}

There are {t['factors']} distinct row–chart–factor incidences with an identified equation. Of these, {e.get('chart guard',0)} are excluded by elementary chart guards and {e.get('other all-height proof',0)} by further all-height arguments. The {e.get('open',0)} open incidences include {t['open_genus'].get('exact genus',0)} with exact plane genus and {t['open_genus'].get('genus interval',0)} with a certified interval. The columns give the normalization genus of the plane projection and the coordinate used for each height. Open status leaves the existence of an ordinary rational lift undecided.{genus_note} A factor can occur in several rows or have bounds in two different coordinates. The inventory includes named chart divisors removed before sieving and credits each exclusion in its own row. [Genus calculations](four_pool_genus.py) · [Chart-divisor reconstruction](four_pool_guards.py)

All-height exclusion credits by incidence are {by_credit}. The H27 598 Prym proof applies to every occurrence of each of the three certified Piezas polynomials, including `c3249e79461916cc` on the final row `0,565,574,597`. The DKMS rank-one Chabauty proof applies to the two copies of the signed (4,4) factor. [Disproof arguments and arithmetic inputs](../disproof/REPORT.md#the-342-locally-soluble-four-mark-rows)

A common rank-zero elliptic quotient excludes {nlines} rational-component incidences at all heights. On the signed DKMS factors `d728e96fcb1df1bb`, `2cfdd3bde2a0e5db` and `065bdf994f3421c6`, take $t=r+1,-r,(r+1)/r$ respectively. The product of the square ordinate $U$ and the square scale $D$ equals $2t(t^2+1)$ times a nonzero rational square. Thus $X=2t$ is an abscissa on $Y^2=X^3+4X$. Two-descent gives rank zero, and its four rational points are infinity, $(0,0)$ and $(2,\\pm4)$. Their inverse images are chart boundaries. The native factor `c23aec0e96c66b8e`, $vu-v-u=0$, reduces to the second signed factor under $u=r^2U$, $v=U$. [Identities and exhaustive torsion check](four_dkms_rank_zero_lines.py) · [Certificate](four_low_batch/dkms_rank_zero_lines.json)

{conic_note}

Completed projection bounds by incidence are {projection}. For a reduced fraction $a/b$ with $b>0$, $H(a/b)=\\max(|a|,b)$. {height_note} [Regconf search and decoding conventions](../regconf/REPORT.md#10-four-mark-projection-batch) · [Refl exact Piezas search](four_low_batch.py) · [Symmetric DKMS search](four_dkms_sieve.py)

The searches and decoded checkpoints have yielded **{t['ordered_tuples']} distinct ordered rational tuples** satisfying their original marks and all 21 square tests. Exactly {t['distinct_nonzero']} have seven distinct nonzero entries. The disjoint counts are {t['containing_zero']-t['both_degeneracies']} with zero and distinct entries, {t['repeated']-t['both_degeneracies']} with repeated entries and no zero, and {t['both_degeneracies']} with both degeneracies. The list preserves the recorded ordering and common sign. The table counts projection-search outputs. Separate catalogue controls appear in the seed audit, and boundary components removed at the start of an ordinary search can have further points. [Every tuple with row and source](four_pool_tuples.tsv) · [Regconf pair and boundary replay](four_pool_regconf_lifts.py) · [Catalogue seed controls](exceptional_seed_components.json)

| Ordered entries $x_0,\\ldots,x_6$ | Row keys | Exact degeneracies |
|---|---|---|
"""+'\n'.join(table)+'\n\n'+report_rows(lines)+'\n<!-- pool-census-end -->'
    if t['pending_regconf_pair_replays']:text=text.replace('The list preserves',f"Independent boundary replay is pending on {len(t['pending_regconf_pair_replays'])} source checkpoints. The list preserves")
    report_path=Path('REPORT.md');doc=report_path.read_text()
    if '<!-- pool-census-start -->' in doc:
        start=doc.index('<!-- pool-census-start -->');end=doc.index('<!-- pool-census-end -->')+len('<!-- pool-census-end -->')
        doc=doc[:start]+text+doc[end:]
    else:doc=doc.replace('#### Further rows from the low-degree end',text+'\n\n#### Further rows from the low-degree end')
    roster=read(ROOT/'final_roster.json')
    replay=optional(ROOT/'final_summary.json')
    completed=set(replay.get('rows',[]))
    expected=set(roster)-{'315,567,590,606','0,565,574,586'}
    if expected<=completed:
        assert completed-expected=={'0,565,595,600'}
        assert (REG/'0,565,574,586'/'result.json').exists()
        assert (ROOT/'315,567,590,606'/'dkms_result.json').exists()
        c=replay['totals']
        paragraph=(f"**computational, unformalized.** All 20 original rows have a saved result. "
            f"The 19 new refl Piezas searches, including the additional row, covered {c['factor incidences']} "
            f"nonguard factor incidences by a signed $r$-height bound of $10^6$ or an all-height proof. "
            f"The native sieve ran on {c['factor incidences covered by the native sieve']} incidences in "
            f"{c['groups']} groups. Replay checked {c['ordinary transverse witnesses']} ordinary modular witnesses "
            f"and recovered {c['distinct ordered boundary tuples']} distinct boundary tuples and {c['ordinary 21/21']} ordinary septuples. "
            f"Together with the DKMS row and the previous 88 rows, this brought refl's total to 108 rows. "
            f"[Piezas rows and counters](four_low_batch/final_summary.json) · [Final Piezas replay](four_low_batch/final_replay.log)")
        start='<!-- final-computation-start -->';end='<!-- final-computation-end -->'
        block=start+'\n'+paragraph+'\n'+end
        if start in doc:
            i=doc.index(start);j=doc.index(end,i)+len(end);doc=doc[:i]+block+doc[j:]
        else:
            title='#### Final cohort of 20 rows';doc=doc.replace(title,title+'\n\n'+block,1)
    order_file=ROOT/'expensive_order.json'
    if order_file.exists():
        from collections import defaultdict
        by_row=defaultdict(list)
        for line in lines:by_row[line[0]].append(line)
        keys=read(ROOT/'expensive_cohort.json')
        later=optional(ROOT/'expensive_second_cohort.json')
        cohort=[line for key in keys for line in by_row[key] if line[4]]
        bounded=sum('H(r)<=1000000 (refl)' in line[8] for line in cohort)
        excluded=sum(line[7]=='excluded at all heights' for line in cohort)
        overlap=sum(line[7]=='excluded at all heights' and 'H(r)<=1000000 (refl)' in line[8] for line in cohort)
        open_lines=[line for line in cohort if line[7]=='open']
        low=[line for line in open_lines if int(line[6].split('..')[0].split()[0])<=3]
        low_text=', '.join(f'`{line[4]}` on `{line[0]}` ($g={line[6]}$)' for line in low)
        low_note=f' Among the open factors, {len(open_lines)-len(low)} have certified genus at least 4.'
        if low:low_note+=f' The remaining projections are {low_text}.'
        modeled=sum(any(t[4] for t in by_row[key]) for key in keys)
        done=sum((ROOT/key/'result.json').exists() or (ROOT/key/'dkms_result.json').exists() for key in keys)
        tuples={tuple(v[f'x{i}'] for i in range(7)) for v in csv.DictReader(open('four_pool_tuples.tsv'),delimiter='\t') if v['row'] in keys}
        zeros=sum('0' in xs for xs in tuples);repeats=sum(len(set(xs))<7 for xs in tuples)
        checks=[]
        n_fibres=n_grids=interpolated=0
        for key in keys:
            check_path=ROOT/key/('dkms_check.json' if key.startswith('315,') else 'piezas_check.json')
            if check_path.exists():
                checks.append(len(read(check_path)))
                model_name='dkms_model.json' if key.startswith('315,') else 'model.json'
                m=read(ROOT/key/model_name);a,b=m['systems'];n_fibres+=2*len(a)*len(b)
                if key.startswith('315,'):
                    grids=sum((ROOT/key/('dkms-pair-'+tag(f+'\n'+g))/'model.json').exists() for f in a for g in b)
                else:grids=len(m.get('interpolated_pairs',{})) or int('degree_bounds' in m)
                interpolated+=bool(grids);n_grids+=grids
        rank_records=optional(ROOT/'expensive_elliptic.json')
        ranks=Counter(tuple(p['rank_bounds']) for key in keys for p in rank_records.get(key,{}).values())
        rank_text=', '.join(f'{n} '+(f'have rank {a}' if a==b else f'have rank between {a} and {b}') for (a,b),n in sorted(ranks.items()))
        audit=f'Exact integer interpolation supplied {n_grids} resultant grids on {interpolated} rows. Original marked points modulo primes were recovered on {len(checks)} rows ({sum(checks)} row–prime checks). Two independent specializations of each source resultant gave the recorded factors with multiplicity on {n_fibres} polynomial fibres. [Piezas replay](four_expensive_piezas_check.py) · [DKMS replay](four_expensive_dkms_check.py)'
        if rank_text:audit+=f' Among the quadratic genus-one projections tested, {rank_text}. [Rank bounds and torsion](four_low_batch/expensive_elliptic.json)'
        replay_file=ROOT/'expensive_piezas_summary.json'
        replay=optional(replay_file)
        if replay and set(replay['rows'])=={key for key in keys if key.startswith('0,')}:
            totals=replay['totals']
            audit+=f' Replay checked the {totals["groups"]} Piezas group masks, refactored their surviving rational fibres and recovered {totals["distinct ordered boundary tuples"]} distinct boundary tuples. [Piezas replay totals]({replay_file}) · [DKMS rational-fibre replay](four_low_batch/expensive_dkms_check.log)'
        guard_text=(r'The Vieta step uses two distinct finite regular fifths of a quadruple $a,b,c,d$. If $abcd=1$, the fifth equation is linear with coefficient $-4(e_1+e_3)$, where $e_i$ are the elementary symmetric functions of the quadruple. The identity $a(e_1+e_3)=(1+ab)(1+ac)(1+ad)$ makes that coefficient nonzero on the ordinary locus. '
                    r'On mixed row `0,315,598,603`, the regular fifth on positions $(0,1,3,5,6)$ recovers the spare using the known sibling at position 4. Substituting it into the equations for $(0,1,2,4,5)$ and $(1,2,4,5,6)$ gives four nonguard plane factors. [Four-factor model](four_low_batch/0,315,598,603/model.json)')
        pencil_text=(r'On `0,601,602,607` the coordinate $1/(k-2)+1/(r-3)$ moves the poles away from the boundary singularities. For the projections of degrees 70 and 98, the binary discriminants have 160 and 222 simple geometric roots modulo 65521. They lift to distinct branch values in characteristic zero. Riemann–Hurwitz gives geometric genus at least 11 and 14, respectively. [Branch counts and geometric-integrality checks](four_low_batch/0,601,602,607/geometry.json) · [Discriminant interpolation](four_genus_bound.py)')
        result=['#### Expensive end of the remaining 198 rows','',
            f'Of {len(keys)} rows claimed in descending complexity order, {modeled} have a certified plane decomposition and {done} have a completed search or an all-height exclusion on every factor. The inventory identifies {len(cohort)} row–factor incidences for these rows, including {excluded} all-height exclusions and {len(open_lines)} open incidences. The signed $r$-height sieve through $10^6$ covered {bounded} incidences, of which {overlap} also have an all-height exclusion. The searches recovered {len(tuples)} distinct marked 21/21 tuples on this cohort. Of these, {zeros} contain zero and {repeats} have repeated entries. [Frozen priority order](four_low_batch/expensive_order.json) · [Worker and claim logic](four_expensive_batch.py) · [Tuples and exact degeneracy reasons](four_pool_tuples.tsv)','',
            'The frozen priority reverses regconf’s low-first order. For each of the 198 rows the proxy takes the lexicographic minimum over source systems of the maximum total degree of an equation, the sum of those degrees and the total monomial count. Each worker claimed its next row under the shared ledger lock. For larger Piezas resultants, each pair of source factors has a separate exact integer interpolation grid with Sylvester degree and divisor bounds. For eligible DKMS rows the other two exterior entries are the roots of the regular-fifth quadratic of a distinguished exterior and the three base entries. Their sum and product determine the forced spare by Vieta. The remaining two marked equations give necessary norms in the distinguished exterior. Rational lifts check both orderings and every original mark. [Piezas model builder](four_low_model.py) · [Pair interpolation](four_interpolated_resultant.py) · [Symmetric DKMS chart](four_expensive_mixed.py)','',
            guard_text,'',pencil_text,'',low_note.strip()+' '+audit,'','| Row | Refl model | Search or last completed step |','|---|---|---|']
        for key in keys:
            p=ROOT/key
            model=next((x for x in (p/'model.json',p/'dkms_model.json') if x.exists()),None)
            final=next((x for x in (p/'result.json',p/'dkms_result.json') if x.exists()),None)
            if final:
                assert set(read(final)['factors'])==set(read(model)['forms']),(key,'incomplete search file')
                assert all(line[7]=='excluded at all heights' or 'H(r)<=1000000 (refl)' in line[8] for line in by_row[key] if line[3] in (PIEZ,DKMS)),(key,'uncovered factor')
            logs=(p/'expensive.log').read_text(errors='replace').splitlines()
            label='plane factorization in progress'
            if model:label='factor search pending or in progress'
            if logs and (logs[-1].endswith('EXIT 124') or ' 124 ' in logs[-1]):label='time limit reached'
            elif logs and ('STAGE' in logs[-1] and ' 1 ' in logs[-1] or logs[-1].endswith('EXIT 1')):label='attempt incomplete'
            status='[complete]('+str(final)+')' if final else '['+label+']('+str(p/'expensive.log')+')'
            result.append(f'| `{key}` | '+(f'[plane factors]({model})' if model else 'open')+' | '+status+' |')
        if later:
            covered=[v for key in later for v in by_row[key] if v[4]]
            finished=sum(by_row[key][0][1] in ('covered at the factor bounds','excluded at all heights') for key in later)
            complete_models=sum(any(v[4] for v in by_row[key]) for key in later)
            closed=sum(v[7]=='excluded at all heights' for v in covered)
            million=sum('H(r)<=1000000 (refl)' in v[8] for v in covered)
            traced={tuple(v[f'x{i}'] for i in range(7)) for v in csv.DictReader(open('four_pool_tuples.tsv'),delimiter='\t') if v['row'] in later}
            result.extend(['','#### Second expensive-end run','',
                f"{len(later)} rows claimed, {complete_models} with a certified projection, {finished} fully searched or excluded. Of {len(covered)} recorded factor incidences, {closed} have an all-height exclusion and {million} carry the exact signed $r$-height bound $10^6$. The tuple ledger records {len(traced)} distinct ordered 21/21 tuples for this run, including {sum('0' in xs for xs in traced)} containing zero and {sum(len(set(xs))<7 for xs in traced)} with repeated entries. [Claimed rows](four_low_batch/expensive_second_cohort.json) · [Factor inventory](four_pool_factors.tsv) · [Tuples and degeneracies](four_pool_tuples.tsv)", '',
                'For DKMS rows without a forced spare, the regular-fifth quadratic of the distinguished exterior gives the sum and product of its siblings. Pairwise resultants and the coefficient determinant of the spare quadratics give the necessary projection. Each surviving rational fibre is checked against the original marks. [DKMS model and decoder](four_expensive_mixed.py)', '',
                'Large integer resultants can be recovered before reaching the Sylvester degree bound in the second coordinate. The absolute coefficient bound is the product of the row norms of the Sylvester matrix. Once the product of the sampled ordinates exceeds twice this bound, the interpolation remainder determines each constant coefficient modulo that product. Subtracting the unique signed coefficient and dividing by the variable recovers the next one. [Exact reconstruction](four_interpolated_resultant.py)', '',
                '| Row | Status |', '|---|---|'])
            dkms_open=ROOT/'315,561,596,597'/'rank_one_spare.json'
            if dkms_open.exists() and (dkms_open.parent/'rank_one_multiples.json').exists():
                result[-2:-2]=[
                    r'On `315,561,596,597`, factor `488a6d82a178117c` has rank-one projection 128a2, $y^2=x^3+x^2-9x+7$. The distinguished exterior and the scaled spare are rational functions on the elliptic curve, and all generic guards hold. The remaining lifts require square roots of the scale and the sibling discriminant. Their norms have different odd factors, $3r^2+8r+3$ and an irreducible sextic respectively. The two independent quadratic extensions are ramified. On the elliptic base, the scale, the sibling discriminant and their product have 8, 12 and 8 geometric places of odd order. At each ramified place exactly two of the three characters ramify. Riemann–Hurwitz gives the degree-four cover genus $1+(8+12+8)/2=15$. All 242 points $n(3,4)+t$ for $|n|\le60$ and $t\in\{O,(1,0)\}$ were checked. Eight were chart exceptions, two had zero scale and the other 232 had nonsquare scale. [Generic spare and ramification](four_low_batch/315,561,596,597/rank_one_spare.json) · [Multiples and saturation check](four_low_batch/315,561,596,597/rank_one_multiples.json) · [Replay](four_dkms_rank_one_spare.py)', '']
            descent=optional(dkms_open.parent/'quartic_descent.json')
            if descent:
                assert len(descent['open_classes'])==3 and len(descent['rank_zero_classes'])==21
                result[-2:-2]=[r'For the same factor put $s=r+1/r$, $A=rU$ and $w=(32(s+2)A-17s^2-92s-132)/(3s+10)$. Then $w^2=25s^2+124s+164$. In the rational coordinate $x=(w-5s-14)/8=a/b$ the three square tests use seven primitive binary forms. Their pairwise resultants have prime support $2,3,7$. At all other primes each form has even valuation. Real signs and local square classes leave 24 possibilities. For 21 of them a rank-zero elliptic quartic exhausts the possible abscissas. Its torsion points and the exceptional fibres give no ordinary lift. The other three square-class vectors require a second descent. They are $(-1,-1,-3,-3,1,1,-3)$, $(-1,1,-2,2,-1,-1,2)$ and $(1,1,3,3,1,1,3)$. [Binary forms, quartic torsion and exact exceptional fibres](four_low_batch/315,561,596,597/quartic_descent.json) · [Square-class descent](four_dkms_quartic_descent.py)', '']
            if (dkms_open.parent/'class_chabauty.json').exists():
                result[-2:-2]=[
                    r'**All three classes are excluded at every height.** The product of the first five binary forms gives the genus-two quotient $Y^2=\epsilon x(x+1)(9x^2-1)(x^2+6x+1)$ with $\epsilon=+1,-1,+1$ for the three displayed vectors. Put $z=-\epsilon/x$ and rescale $Y$ by $x^{-3}$. The monic quintic then factors into three linear factors and one quadratic over the rationals. The quadratic field is $\mathbb Q(\sqrt{2})$ and has certified class number one. Odd-degree two-descent on each Jacobian starts with 18 independent $S$-unit classes in $\mathbb Q^3\times\mathbb Q(\sqrt{2})$, $S=\{2,3,7\}$. The norm condition, the real image and the exact local Kummer images of dimensions 5, 3 and 4 leave dimension 4. Rational two-torsion has dimension 3. Thus both Mordell–Weil ranks are at most one. [Rank certificates and local samples](four_low_batch/315,561,596,597/class_rank.json) · [Two-descent](four_dkms_class_rank.py)', '',
                    r'For each vector the seven homogeneous square tests modulo 5 force $[a:b]=[1:0]$, allowing either unit square class of the coordinate scale and allowing zeros. Thus $z\equiv0\pmod5$. On the positive twist the two disks contain $(0,\pm3)$, and on the negative twist they contain $(-5,\pm16)$. Write $P$ for the indicated positive-ordinate point and $G=[P-\infty]$. In each reduced Jacobian $G$ has order 6. Translate $6G$ by $P$ and a rational Weierstrass point to compute its first-order integrals in the basis $dz/(2Y),z\,dz/(2Y)$. After division by 5 the two log directions are $(4,3)$ and $(0,4)$ modulo 5. They are nonzero, proving rank one. The annihilating differential is nonzero at both centres on each twist, so its integral has at most one zero in each disk. Each disk already has its displayed rational point. These give $x=\infty$ or $x=-1/5$, poles of $s=r+1/r$ and excluded by the checked exceptional fibres. [Cantor translations and Chabauty data](four_low_batch/315,561,596,597/class_chabauty.json) · [Disk computation](four_dkms_class_chabauty.py)', '',
                    r'In the quotient coordinate, $s^2-4=(4/(5x+1))^2 x(x+1)(x^2+6x+1)$. Since $r-1/r$ is its square root, $x=0,-1$ are branch values on 128a2, so the divisor of $x/(x+1)$ is even. Its values at $O,P,T$ are $-1/4,-1/2,1$. Dividing by the identity value gives the descent character. The first and third classes require even $n$ and torsion translate $T$, and the second requires even $n$ and the identity translate. In each of these cosets the box $|n|\le60$ contains three chart exceptions and 58 other points. All 58 fail both the scale and the sibling-discriminant square tests. At $n=0,2,4$ both torsion translates are chart exceptions. At $n=-2$ they give $r=-41/21,-21/41$ respectively, and each fails both square tests. Both translates also fail both tests at $n=-4,-6,6$. The seven binary-form tests were recorded for all 232 nonboundary points of the full 242-point box. [Class membership for every multiple](four_low_batch/315,561,596,597/class_multiples.json) · [Exact enumeration](four_dkms_class_multiples.py)', '']
            second_replay=optional(ROOT/'expensive_second_piezas_summary.json')
            dkms_log=ROOT/'expensive_second_dkms_check.log'
            if second_replay and dkms_log.exists():
                assert set(second_replay['rows'])=={k for k in later if k.startswith('0,')}
                audit_rows={k for k in later if k.startswith('315,')}
                checked=[line.split() for line in dkms_log.read_text().splitlines() if 'rational fibres replayed' in line]
                assert len(checked)==len(audit_rows) and {v[0] for v in checked}==audit_rows
                nchecked=sum(len(read(ROOT/k/('dkms_check.json' if k in audit_rows else 'piezas_check.json'))) for k in later)
                pairs=sum(prod(len(side) for side in read(ROOT/k/('dkms_model.json' if k in audit_rows else 'model.json'))['systems']) for k in later)
                for k in later:
                    is_dkms=k in audit_rows
                    model=read(ROOT/k/('dkms_model.json' if is_dkms else 'model.json'))
                    completed=read(ROOT/k/('dkms_result.json' if is_dkms else 'result.json'))
                    assert completed['factors'].keys()==model['forms'].keys()
                    assert all(v[7]=='excluded at all heights' or 'H(r)<=1000000 (refl)' in v[8] for v in by_row[k] if v[4])
                result[-2:-2]=[f'Independent checks recovered the original marked residues on all {len(later)} rows ({nchecked} row–prime checks) and reproduced {2*pairs} complete polynomial fibres with factor multiplicities. Search replay checked {second_replay["totals"]["groups"]} Piezas sieve groups and {sum(int(v[1]) for v in checked)} rational DKMS fibres. [Piezas replay](four_low_batch/expensive_second_piezas_summary.json) · [DKMS replay](four_low_batch/expensive_second_dkms_check.log)', '']
            for key in later:
                result.append(f'| `{key}` | [{by_row[key][0][1]}]({ROOT/key/"expensive.log"}) |')
        for wave in ('third','fourth','final'):
            wave_rows=optional(ROOT/f'expensive_{wave}_cohort.json')
            if not wave_rows:continue
            dkms={key for key in wave_rows if key.startswith('315,')}
            cohort=[v for key in wave_rows for v in by_row[key] if v[4]]
            remaining=[v for v in cohort if v[7]=='open']
            searched=sum('H(r)<=1000000 (refl)' in v[8] for v in cohort)
            finished=[]
            for key in wave_rows:
                prefix='dkms_' if key in dkms else ''
                path=ROOT/key/(prefix+'result.json')
                if key in completed_refl:
                    model=read(path.with_name(prefix+'model.json'))
                    assert read(path)['factors'].keys()==model['forms'].keys()
                    assert all(v[7]=='excluded at all heights' or 'H(r)<=1000000 (refl)' in v[8] for v in by_row[key] if v[4])
                    finished.append(key)
            with open('four_pool_tuples.tsv') as stream:
                tuples={tuple(v[f'x{i}'] for i in range(7)) for v in csv.DictReader(stream,delimiter='\t') if v['row'] in wave_rows}
            result.extend(['',f'#### {wave.title()} expensive-end run','',
                f'{len(finished)} of {len(wave_rows)} rows have a result covering every factor. Of {len(cohort)} row–factor incidences, {len(cohort)-len(remaining)} are excluded at all heights and {searched} carry the exact signed bound $H(r)\\le10^6$. The searches returned {len(tuples)} distinct ordered 21/21 tuples, including {sum("0" in xs for xs in tuples)} containing zero and {sum(len(set(xs))<7 for xs in tuples)} with repeated entries. [Claimed rows](four_low_batch/expensive_{wave}_cohort.json) · [Factor statuses](four_pool_factors.tsv) · [Exact degeneracy reasons](four_pool_tuples.tsv)', ''])
            if wave=='final':
                result.extend([r'The remaining 27 unclaimed rows comprised 22 DKMS and five Piezas rows. Regconf took the three previously unclaimed partial rows and completed all four partial rows. Its per-factor searches are archived under [315,561,567,602](../regconf/four_mark_batch/315,561,567,602/result.json), [315,561,576,599](../regconf/four_mark_batch/315,561,576,599/result.json), [315,561,578,601](../regconf/four_mark_batch/315,561,578,601/result.json) and [315,567,583,606](../regconf/four_mark_batch/315,567,583,606/result.json). [Search ledger](exceptional_loci.tsv)', ''])
                result.extend([r'For the five Piezas eliminants, Taylor expansion at distinct common boundary roots of the two source forms gives their multiplicities $m,n$ at each centre. Each local intersection contributes at least $mn$ to the valuation of the homogeneous resultant. The calculation uses $k=0,1$ and $r=0$, then applies the same bound at infinity after rescaling the eliminated coordinate. Integer interpolation, exact divisions, and full-polynomial checks on additional fibres certify each factorization. [Degree and divisor bounds](four_resultant_divisors.py) · [Integer interpolation](four_interpolated_resultant.py) · [Independent model checks](four_expensive_piezas_check.py)', ''])
                result.extend([r'Two rational projections are excluded at every height by the DKMS square condition on $U$. On `315,561,578,579`, factor `c689fd53392b9b6d` forces $2Ur^2=(r+1)^2$. On `315,561,576,579`, factor `0468de38277a0a55` forces $2Ur^2=1$. In each ordinary fibre, $U$ is one half times a nonzero rational square. [Exact square-class identities](four_low_batch/dkms_double_square.json) · [Replay](four_dkms_double_square.py)', ''])
                abscissa=optional(ROOT/'dkms_genus_two_abscissa.json')
                if abscissa:
                    fibres=sum(len(v['pairs']) for v in abscissa['rows'].values())
                    traces=sum(len(v['trace']) for v in abscissa['rows'].values())
                    result.extend([rf'The reciprocal genus-two projections `7c6478ad2dad991d` on `315,561,578,581` and `f0d306b2c3938141` on `315,561,578,583` have an additional exact search. On the first chart take the signed branch $v^2=U$ and $a=r(v-1)$. On the second chart first apply $(r,U)\mapsto(1/r,r^2U)$. Both give $y^2=a(a^5-12a^3+8a^2+36a-32)$. PARI found {len(abscissa["points"])} affine rational points through $H(a)\le10^8$. Across the two rows the inverse gave {fibres} signed fibres outside $r=0,\pm1$ and {traces} decoded tuples. [Points, fibres and traces](four_low_batch/dkms_genus_two_abscissa.json) · [Change of variables and replay](four_dkms_genus_two_abscissa.py)', ''])
                proof=optional(ROOT/'dkms_reciprocal_chabauty.json')
                if proof:
                    assert proof['rank']['rank_upper']==1 and proof['disks']['log_direction']==[1,4]
                    assert all(any(line[4]==item['factor'] and line[7]=='excluded at all heights' for line in by_row[key]) for key,item in proof['factors'].items())
                    result.extend([r'**Two genus-three factors are excluded at every height.** For `99920af22e582fad` on `315,561,576,578` set $w=r+1$. For `f14f9d4ae8d4d8dd` on `315,561,576,577` set $w=-r$. In both cases the discriminant forces $t^4-4t^3-2t^2+28t-31$ to be a square, with $t=w+1/w$. Since $t^2-4=(w-1/w)^2$, putting $z=4/(t-2)$ gives the same genus-two quotient $v^2=z^5+17z^4-16z^3+224z^2+512z+256$. Two-descent over the quartic field defined by $x^4-2x^2-1$ gives Jacobian rank at most one. The divisor $[(0,16)-\infty]$ has order 22 modulo 5 and nonzero formal logarithm after multiplication by 22, proving rank one. On the residue disks allowed by the two square conditions, the annihilating differential reduces to $(4-z)\,dz/(2v)$ and has no zero. Each disk therefore contains a single rational point. They are $(0,\pm16)$, $(8,\pm336)$ and infinity. The corresponding values $w=0,\infty,1,2,1/2$ give boundary fibres or no ordinary lift. [Exact rank, residue disks and exceptional fibres](four_low_batch/dkms_reciprocal_chabauty.json) · [Replay](four_dkms_reciprocal_chabauty.py)', ''])
            if wave=='fourth':
                extra=[read(ROOT/key/'partial_u.json') for key in PARTIAL_KEYS if (ROOT/key/'partial_u.json').exists()]
                nclosed=sum(sum(v['excluded'] for v in m['low_components'].values()) for m in extra)
                result.extend([f'The four previously partial rows now have independent signed-$r$ searches. The three DKMS rows also have complete searches in the original coordinate $u=r^2U$ through $H(u)\\le 10^6$. Intersections with the signed chart exclude {nclosed} original factor incidences at all heights. [Native $u$ search and intersections](four_partial_dkms.py) · [Independent replay](four_low_batch/expensive_partial_u_check.log)', ''])
                if (ROOT/'dkms_double_square.json').exists():
                    result.extend([r'On `315,561,562,597` the genus-one factors `91a40d03ec7cb46a` and `fe0a2bf7d7294478` are excluded at every height. Put $a=rU$, $b=1+r$ and take $s=+1,-1$ respectively. On each factor, $UD=2[b^2a(a+sb)(2a-b)/(a^2-2sab-b^2)]^2$, where $D=(r^2U-1)(U-1)(r^2U-b^2)b^2$ is the DKMS scale. The denominator is nonzero for rational $a/b$ because its vanishing would give $(a/b-s)^2=2$. An ordinary lift requires both $U$ and $D$ to be nonzero rational squares. [Exact polynomial divisions](four_dkms_double_square.py) · [Factor certificates](four_low_batch/dkms_double_square.json)', ''])
            if len(finished)==len(wave_rows):
                assert all('H(r)<=1000000 (refl)' in v[8] for v in remaining)
                low=[v for v in remaining if int(v[6].split('..')[0].split()[0])<=3]
                note=f'{len(remaining)} incidences remain open above the stated height bound.'
                if low:
                    note+=' The open projections with a genus lower bound at most three are '+', '.join(f'`{v[4]}` on `{v[0]}` (genus {v[6]})' for v in low)+'.'
                elif remaining:
                    least=min(int(v[6].split('..')[0].split()[0]) for v in remaining)
                    note+=f' Every such projection has certified geometric genus at least {least}.'
                result.extend([note,''])
            replay=optional(ROOT/f'expensive_{wave}_piezas_summary.json')
            dlog=ROOT/f'expensive_{wave}_dkms_check.log'
            if replay and dlog.exists():
                assert set(replay['rows'])==set(wave_rows)-dkms
                checks=[s.split() for s in dlog.read_text().splitlines() if 'rational fibres replayed' in s]
                assert len(checks)==len(dkms) and {v[0] for v in checks}==dkms
                npoints=sum(len(read(ROOT/key/('dkms_check.json' if key in dkms else 'piezas_check.json'))) for key in wave_rows)
                nfibres=sum(2*prod(map(len,read(ROOT/key/('dkms_model.json' if key in dkms else 'model.json'))['systems'])) for key in wave_rows)
                result.extend([f'The model checks recovered {npoints} original marked reductions and replayed {nfibres} complete resultant fibres. Independent search replay checked {replay["totals"]["groups"]} Piezas sieve groups and {sum(int(v[1]) for v in checks)} DKMS rational fibres. [Piezas replay](four_low_batch/expensive_{wave}_piezas_summary.json) · [DKMS replay](four_low_batch/expensive_{wave}_dkms_check.log)', ''])
            result.extend(['| Row | Model | Search result |','|---|---|---|'])
            for key in wave_rows:
                prefix='dkms_' if key in dkms else ''
                model=ROOT/key/(prefix+'model.json')
                out=ROOT/key/(prefix+'result.json')
                result.append(f'| `{key}` | '+(f'[decomposition]({model})' if model.exists() else 'pending')+' | '+(f'[complete]({out})' if key in completed_refl else 'pending')+' |')
        start='<!-- expensive-run-start -->';end='<!-- expensive-run-end -->'
        block=start+'\n'+'\n'.join(result)+'\n'+end
        if start in doc:
            i=doc.index(start);j=doc.index(end,i)+len(end);doc=doc[:i]+block+doc[j:]
        else:doc=doc.replace('<!-- pool-census-start -->',block+'\n\n<!-- pool-census-start -->',1)
    from re import subn
    coverage=(f'The projection searches cover {bounded_rows} of the 342 at the recorded factor bounds. '
              if not whole else f'Of these, {bounded_rows} rows are searched at the recorded factor bounds and {whole} are excluded at all heights. ')
    headline=(f"**computational, unformalized** — Of the 352 four-mark rows, 342 have ordinary points over the reals "
        f"and every $p$-adic field. The other ten have empty ordinary loci over every characteristic-zero field. "
        f"{coverage}The searches give {t['ordered_tuples']} distinct ordered tuples passing all 21 square tests, including {t['distinct_nonzero']} with seven distinct nonzero entries. "
        f"[Pool-wide inventory and all tuples](#all-342-locally-soluble-four-mark-rows)")
    doc,n=subn(r'(?m)^\*\*computational, unformalized\*\* — Of (?:the )?352 four-mark rows,.*$',lambda _:headline,doc,count=1)
    assert n==1
    tmp=report_path.with_suffix('.tmp');tmp.write_text(doc);tmp.replace(report_path)
if __name__=='__main__':main()
