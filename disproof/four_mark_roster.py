"""Refresh the disproof roster from the shared ledger and the stored component certificates."""
import csv
import json
import os
import sys
from pathlib import Path
from collections import defaultdict

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'disproof'
REFL=ROOT/'refl'
REPORT_REF = '../disproof/REPORT.md'

def load(path):
    return json.loads(path.read_text())

def component_proofs():
    from four_mark_torsion6 import FACTOR_ID, PLANE
    edge_proof = ('Lean RankZeroExclusions.no_second_edge', '../lean/Disproof/RankZeroExclusions.lean')
    proofs = defaultdict(dict)
    cuts = load(HERE/'four_mark_intersections.json')
    for key, records in cuts.items():
        for rec in records:
            method = ('generic guard and exceptional fibres' if rec['generic_guard']
                      else 'intersection of ordinary Piezas projections')
            proofs[key][rec['factor_id']] = (method, '../disproof/four_mark_intersections.json')
    proofs['0,565,568,572']['e02087d97267f438'] = ('rank-one diagonal genus-two quotient', '../disproof/four_mark_diagonal.py')
    proofs['315,316,560,579']['c66eee5e1bfdb973'] = ('DKMS conic and exterior-coordinate elimination', '../disproof/four_mark_boundary.py')
    proofs['315,561,596,597']['6a35dfa1d8cbadd2'] = ('rank-zero elliptic quotient of the scale and edge squares', '../disproof/four_mark_signed_conic.py')
    proofs['0,596,599,610']['81dd3d98e9afb94d'] = ('distinct spare and second-edge obstruction', '../disproof/four_mark_distinct_spare.py')
    from four_mark_fourth_and_fifth import COMMON_ROOTS, COMMON_ROW, CONIC_ROW, CONIC_TAG
    for tag in COMMON_ROOTS:
        proofs[COMMON_ROW][tag] = ('intersection with the four-omission plane', '../disproof/four_mark_fourth_and_fifth.py')
    proofs[CONIC_ROW][CONIC_TAG] = ('four-omission conic forces the spare to equal entry 5', '../disproof/four_mark_fourth_and_fifth.py')
    from four_mark_pair_permutations import TRANSFER, SOURCE
    for tag in TRANSFER:
        proofs[SOURCE][tag] = ('Piezas pair permutation to excluded target factor', '../disproof/four_mark_pair_permutations.py')
    for key, entries in load(HERE/'four_mark_pair_permutations.json').items():
        for tag in entries:
            proofs[key][tag] = ('intersection after a Piezas pair permutation', '../disproof/four_mark_pair_permutations.json')
    for key, entries in load(HERE/'four_mark_relabel.json').items():
        for tag in entries:
            proofs[key][tag] = ('intersection after a DKMS base permutation', '../disproof/four_mark_relabel.json')
    omissions = load(HERE/'four_mark_omission_map.json')
    for tag in omissions['excluded'].values():
        proofs[omissions['row']][tag] = ('four quintuple omissions and common regular fourth', '../disproof/four_mark_omissions.py')
    torsion_tag = 'b10d74ed61386a94'
    torsion_plane = load(REFL/'four_low_batch/0,596,599,601/model.json')['forms'][torsion_tag]
    for path in (REFL/'four_low_batch').glob('*/model.json'):
        forms = load(path)['forms']
        if forms.get(torsion_tag) == torsion_plane:
            proofs[path.parent.name][torsion_tag] = ('rank-zero elliptic quotient with nine torsion points', '../disproof/four_mark_torsion9.py')
        if forms.get(FACTOR_ID) == PLANE:
            proofs[path.parent.name][FACTOR_ID] = edge_proof
    for path in (ROOT/'regconf/four_mark_batch').glob('*/model.json'):
        model = load(path)
        if model['chart'].startswith('piezas') and PLANE in (model.get('factors') or []):
            proofs[path.parent.name][FACTOR_ID] = edge_proof
    prym = set(load(HERE/'four_mark_598.json'))
    with (REFL/'four_pool_factors.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            tag = row['factor_id']
            if tag in prym and row['projection_chart'] == 'Piezas (k,r)':
                proofs[row['row']][tag] = ('rank-zero Prym', '../disproof/four_mark_598.py')
            if tag == FACTOR_ID and row['projection_chart'] == 'Piezas (k,r)':
                proofs[row['row']][tag] = edge_proof
            if tag == '9b6e965798c845ad' and row['projection_chart'] == 'DKMS (v,u)':
                proofs[row['row']][tag] = ('rank-one genus-two quotient', '../disproof/four_mark_ranks.py')
    return proofs

def publish(proofs):
    # The search workers own every other field and share this lock.
    os.chdir(REFL)
    sys.path.insert(0,str(REFL))
    from four_low_queue import join
    def update(rows):
        seen = set()
        for row in rows:
            key = row['key']
            if row['family'] != 'four marks' or key not in proofs:
                continue
            seen.add(key)
            entries = []
            published = set()
            for entry in row['excluded_components'].split(';'):
                if not entry.strip():
                    continue
                tag, method, ref = (part.strip() for part in entry.split(':', 2))
                proof = proofs[key].get(tag)
                if proof and method == proof[0] and ref in (proof[1], REPORT_REF):
                    if tag not in published:
                        entries.append(f'{tag}:{method}:{proof[1] if method.startswith("Lean ") else REPORT_REF}')
                        published.add(tag)
                else:
                    entries.append(entry.strip())
            for tag, (method, ref) in proofs[key].items():
                if tag not in published:
                    entries.append(f'{tag}:{method}:{ref if method.startswith("Lean ") else REPORT_REF}')
            row['excluded_components'] = '; '.join(entries)
        assert seen == set(proofs)
        return True
    join(update)

def main():
    proofs = component_proofs()
    if '--publish' in sys.argv:
        publish(proofs)
    with (REFL/'exceptional_loci.tsv').open() as f:
        rows=[r for r in csv.DictReader(f,delimiter='\t') if r['family']=='four marks'
              and r['C_inc']=='0' and r['local_status']=='soluble at every place']
    factors={tag:(g,traces,dims) for tag,g,traces,dims in
             map(json.loads,(HERE/'four_mark_factors.jsonl').read_text().splitlines())}
    components=defaultdict(set)
    for row,tags in load(REFL/'four_branch.json').items():
        components[row].update(tags)
    for path in (REFL/'four_low_batch').glob('*/ordinary.json'):
        components[path.parent.name].update(load(path))
    ranking=load(REFL/'four_rank_search.json')
    ranks=defaultdict(list)
    for key,i,degs,lo,hi,integral in map(json.loads,(HERE/'four_mark_regconf.jsonl').read_text().splitlines()):
        ranks[key].append(f'#{i} g={lo}' if lo==hi and integral else f'#{i} g={lo}..{hi} (projection)')
    rank_results={
        '0,315,596,599': ['#5 elliptic rank 1'],
        '0,564,607,610': ['#2 simple genus-two Jacobian rank 2','#3 simple genus-two Jacobian rank 3'],
        '0,565,572,576': ['#1 elliptic rank 1','#4 simple genus-two Jacobian rank 2'],
        '0,565,574,586': ['#4 elliptic rank 1','#6 elliptic rank 1'],
        '0,565,576,600': ['#0 elliptic rank 1'],
        '0,565,576,608': ['#0 elliptic rank 1'],
        '0,596,597,598': ['1c901df0ff401d45 elliptic quotient rank 1, simple complementary dimension 3'],
        '0,596,599,601': ['b10d74ed61386a94 elliptic quotient rank 0, torsion C9', '692edd46ec37d59f genus 4, two simple genus-two Jacobians of rank 2 each'],
        '0,596,599,610': ['95731a08b44d8a55 elliptic rank 1'],
    }
    rank_results['315,316,560,579'] = ['#3 genus 8, elliptic quotient rank 1, simple genus-three quotient rank at least 4']
    for key in ('315,316,569,595','315,316,578,595','315,567,597,610','315,579,595,612'):
        rank_results[key] = ['physical locus maps to a simple genus-two Jacobian of rank at least 3']
    for key, witness in load(HERE/'four_mark_singletons.json').items():
        dims = witness['remaining_dimensions']
        detail = 'possible proper dimensions up to four: '+','.join(map(str,dims)) if dims else 'no proper rational factor of dimension 1 through 4'
        ranks[key].append(witness['factor_id']+' '+detail)
    for key,results in rank_results.items():
        ranks[key].extend(results)
    direct={tag:allowed for _,tag,_,_,allowed in load(HERE/'four_mark_small_dimensions.json')}
    small=defaultdict(list)
    with (REFL/'four_pool_factors.tsv').open() as f:
        for entry in csv.DictReader(f,delimiter='\t'):
            g=entry['plane_genus']
            if g in ('1','2','3','4'):
                tag=entry['factor_id']
                label=(' simple' if direct[tag]==[] else ' possible dimensions '+','.join(map(str,direct[tag]))) if tag in direct else ''
                status = ('excluded at all heights' if tag in proofs.get(entry['row'], {})
                          else entry['ordinary_rational_status'])
                if tag == 'b10d74ed61386a94':
                    label = ' elliptic quotient of rank 0'
                elif tag == '692edd46ec37d59f':
                    label = ' two simple genus-two factors, ranks 2 and 2'
                elif tag == '1c901df0ff401d45':
                    label = ' elliptic quotient of rank 1, simple complementary dimension 3'
                elif entry['unresolved_or_last_attempt'].startswith('elliptic Jacobian rank'):
                    label += ' '+entry['unresolved_or_last_attempt']
                small[entry['row']].append(f"{tag} g={g} {status}{label}")
    dkms=load(ROOT/'regconf/four_mark_batch/315,560,567,568/model.json')['factors'][6]
    for path in (ROOT/'regconf/four_mark_batch').glob('*/model.json'):
        model=load(path)
        if model.get('chart')=='dkms' and dkms in (model.get('factors') or []):
            i=model['factors'].index(dkms)
            ranks[path.parent.name].append(f'#{i} rank-one genus-two quotient')
    with (HERE/'four_mark_roster.tsv').open('w',newline='') as f:
        fields=('row','ledger_genus','ledger_search','refl_component_constraints','regconf_small_planes','ledger_small_factors','excluded_by_disproof')
        out=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');out.writeheader()
        for row in rows:
            key=row['key']
            tags=components[key].copy()
            for genus,deg,tag,kind in ranking.get(key,{}).get('all_quotients',[]):
                if kind in ('swap','diagonal','quotient'):tags.add(tag+'-'+kind)
            dims=[]
            closed=[f'{tag} {method}' for tag,(method,_) in sorted(proofs.get(key,{}).items())]
            for tag in sorted(tags):
                if tag not in factors:continue
                g,traces,allowed=factors[tag]
                note='simple' if not allowed else ('possible dimensions '+','.join(map(str,allowed)) if traces else 'undetermined')
                dims.append(f'{tag} g={g} {note}')
            out.writerow(dict(zip(fields,(key,row['genus'],row['search_status'],'; '.join(dims),'; '.join(ranks[key]),'; '.join(small[key]),'; '.join(closed)))))
    print('excluded component occurrences',sum(map(len,proofs.values())),'in',len(proofs),'rows')
    print('rows',len(rows),'distinct projected components with Frobenius data',len(factors))

if __name__=='__main__':main()
