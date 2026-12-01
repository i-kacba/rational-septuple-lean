"""Publish the checked elliptic component certificates in the existing ledgers."""
import csv
import io
import json
import os
from collections import Counter
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
REFL = ROOT / 'refl'
sys.path.insert(0, str(REFL))
from four_low_queue import component_exclusions, ledger_lock

C14 = '59882c3d5bd2bf63'
EDGE = 'rank-zero second-edge quotient with six torsion points'
DKMS = 'rank-zero DKMS square-class quotient Y^2=X^3+4X'
VERTICAL = 'two edge squares at r=2 force k=1'
RECIPROCAL = 'reciprocal fixed locus forces r=2 on the finite chart'
MIRRORS = {('560,603,610','1'): 'mirror_line', ('560,604,610','1'): 'mirror_line',
           ('581,601,615','3'): 'mirror_second', ('581,602,614','3'): 'mirror_second'}


def read(path):
    raw = path.read_bytes()
    return raw, list(csv.DictReader(io.StringIO(raw.decode()), delimiter='\t'))


def write(path, raw, rows):
    with NamedTemporaryFile('w', dir=path.parent, delete=False, newline='') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], delimiter='\t',
                                lineterminator='\r\n' if b'\r\n' in raw else '\n')
        writer.writeheader()
        writer.writerows(rows)
        dest = Path(f.name)
    try:
        if path.read_bytes() != raw:
            raise RuntimeError(f'{path} changed during credit update')
        if dest.read_bytes() != raw:
            dest.chmod(path.stat().st_mode & 0o777)
            os.replace(dest,path)
    finally:
        dest.unlink(missing_ok=True)


def publish():
    os.chdir(REFL)
    with ledger_lock():
        pool = Path('four_pool_factors.tsv')
        ledger = Path('exceptional_loci.tsv')
        mirror = ROOT/'disproof/mirror_components.tsv'
        roster = ROOT/'disproof/four_mark_roster.tsv'
        p0, factors = read(pool)
        e0, exceptions = read(ledger)
        m0, mirrors = read(mirror)
        r0, roster_rows = read(roster)
        dkms = json.loads(Path('four_low_batch/dkms_rank_zero_lines.json').read_text())['rows']
        credits = {}
        for r in factors:
            key, tag = r['row'], r['factor_id']
            if r['projection_chart'] == 'Piezas (k,r)' and tag == C14:
                credits[key,tag] = ('RankZeroExclusions.no_second_edge',EDGE)
            elif tag in dkms.get(key,[]) and r['projection_chart'].startswith('DKMS'):
                credits[key,tag] = ('DKMSFermatLines.no_lines',DKMS)
            elif key in ('0,565,568,596','0,565,568,597') and tag in ('ab6971d72600b317','dada50ab440b075f'):
                credits[key,tag] = (('RankZeroExclusions.reciprocal_vertical',RECIPROCAL) if tag=='ab6971d72600b317'
                                    else ('RankZeroExclusions.vertical',VERTICAL))
        counts = Counter(name for name,old in credits.values())
        assert sorted(counts.values()) == [2,2,7,24], counts
        snapshots = {}
        for row in exceptions:
            if row['family'] != 'four marks':
                continue
            key = row['key']
            proofs = component_exclusions(row)
            for (record,tag),(name,old) in credits.items():
                if record != key:
                    continue
                method, ref = 'Lean '+name, '../lean/Disproof/'+name.split('.')[0]+'.lean'
                entries = [(m,r) for m,r in proofs.get(tag,[]) if m not in (method,old)]
                proofs[tag] = [*entries,(method,ref)]
            if any(k==key for k,t in credits):
                row['excluded_components'] = '; '.join(f'{t}:{m}:{r}' for t,entries in proofs.items() for m,r in entries)
                snapshots[key] = row['excluded_components']
        assert snapshots.keys() == {k for k,t in credits}
        for row in factors:
            key,tag = row['row'],row['factor_id']
            if key in snapshots:
                row['excluded_components'] = snapshots[key]
            if (key,tag) in credits:
                assert row['ordinary_rational_status']=='excluded at all heights'
                name,old = credits[key,tag]
                ref = '../lean/Disproof/'+name.split('.')[0]+'.lean'
                why = 'disproof: Lean '+name
                row['all_height_credit_and_reason'] = ' | '.join(dict.fromkeys([why,*row['all_height_credit_and_reason'].split(' | ')]))
                row['sources'] = ' | '.join(dict.fromkeys([*row['sources'].split(' | '),ref]))
        for row in roster_rows:
            if (row['row'],C14) in credits:
                entries = [item for item in row['excluded_by_disproof'].split('; ')
                           if item and not item.startswith(C14+' ')]
                row['excluded_by_disproof'] = '; '.join(sorted([*entries,C14+' Lean RankZeroExclusions.no_second_edge']))
        found = set()
        for row in mirrors:
            key = row['row'],row['component']
            if key in MIRRORS:
                row['status'] = 'excluded (Lean RankZeroExclusions.'+MIRRORS[key]+')'
                found.add(key)
        assert found==MIRRORS.keys()
        for path,raw,rows in ((ledger,e0,exceptions),(pool,p0,factors),(roster,r0,roster_rows),(mirror,m0,mirrors)):
            write(path,raw,rows)
        print(dict(counts), 'mirror component occurrences', len(found))


if __name__ == '__main__':
    publish()
