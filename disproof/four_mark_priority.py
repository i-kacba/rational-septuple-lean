"""Rank rows by the fewest open factors in a complete plane model."""
import csv
import json
from collections import defaultdict
from pathlib import Path

from four_height import EXCLUDED, fmpq_poly, ratroots, root, tag
from four_low_queue import component_exclusions
from four_pool_genus import forms

ROOT = Path(__file__).resolve().parents[1]
REFL = ROOT / 'refl'


def read(path):
    return json.loads(path.read_text())


def tsv(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def census():
    rows = {r['key']: r for r in tsv(REFL/'exceptional_loci.tsv') if r['family']=='four marks'
            and r['C_inc']=='0' and r['local_status']=='soluble at every place'}
    excluded = {key: set(component_exclusions(row)) for key,row in rows.items()}
    genera = {}
    for rec in tsv(REFL/'four_pool_factors.tsv'):
        key, ident = rec['row'], rec['factor_id']
        if rec['ordinary_rational_status']=='excluded at all heights':
            excluded[key].add(ident)
        if ident:
            genera[key,ident] = rec['plane_genus']
    models = defaultdict(list)

    def add(key, chart, path, mapping):
        names = {ident: form for ident, form in mapping.items()}
        if chart=='P':
            excluded[key].update(ident for ident, form in names.items() if form in EXCLUDED)
        elif chart=='V':
            excluded[key].update(ident for ident,form in names.items() if form in {'k','r','k - 1','r - 1','k - r'})
        elif chart=='S':
            signed_guards = {'r','U','r + 1','r - 1','r + 2','2*r + 1','U - 1',
                             'U*r^2 - 1','U*r^2 - r^2 - 2*r - 1'}
            excluded[key].update(ident for ident,form in names.items() if form in signed_guards)
        models[key].append((chart, str(path.relative_to(ROOT)), names))

    for path in sorted(REFL.glob('four_plane_None_*.json')):
        for key, model in read(path).items():
            if key in rows:
                add(key, 'P', path, {tag(s):s for _,s in model['factors']})
    for filename,chart in [('model.json','P'),('dkms_model.json','S')]:
        for path in sorted((REFL/'four_low_batch').glob('*/'+filename)):
            key = path.parent.name
            if key not in rows:
                continue
            model = read(path)
            add(key,chart,path,model['forms'])
            if chart=='P' and path.with_name('geometry.json').exists():
                for ident, info in read(path.with_name('geometry.json')).items():
                    if info.get('excluded') or ('exceptional' in info and not info['exceptional']['hits']):
                        excluded[key].add(ident)
                    genus = info.get('genus') or {}
                    if genus.get('exact'):
                        genera[key,ident] = str(genus['low'])
            if chart=='S':
                for ident in model['forms']:
                    stage=path.with_name(ident+'.dkms.json')
                    if not stage.is_file():continue
                    rec=read(stage)
                    if rec.get('method') in {'ordinary chart guard','no admissible rational constant','generic guard and exceptional fibres'} or rec.get('all_height'):
                        excluded[key].add(ident)
                    genus=rec.get('genus') or {}
                    if genus.get('exact'):genera[key,ident]=str(genus['low'])
    for path in sorted((ROOT/'regconf/four_mark_batch').glob('*/model.json')):
        key = path.parent.name
        if key not in rows:
            continue
        model = read(path)
        if model.get('factors') is None:
            continue
        chart = 'P' if model['chart'].startswith('piezas') else ('S' if model['chart']=='dkms-ratio' else 'V')
        mapping = {}
        for f in forms(model):
            s = str(f).replace('k','U') if chart=='S' else str(f)
            ident=tag(s)
            mapping[ident] = s
            if min(f.degrees())==0:
                m,n=map(int,f.degrees())
                assert m+n>0
                roots=ratroots(fmpq_poly([f[i,0] if m else f[0,i] for i in range(max(m,n)+1)]))
                if not roots or (chart=='V' or chart=='S' and m) and all(not root(q) for q in roots):
                    excluded[key].add(ident)
        add(key, chart, path, mapping)
    return rows, models, excluded, genera


def ranking(rows,models,excluded):
    out = []
    for key in rows:
        candidates = sorted((len(set(fs)-excluded[key]), path, chart, sorted(set(fs)-excluded[key]))
                             for chart,path,fs in models[key])
        out.append((candidates[0][0] if candidates else None, key, candidates))
    return sorted(out, key=lambda x:(x[0] is None,x[0],x[1]))


def main():
    rows, models, excluded, genera = census()
    assert len(rows)==342
    with (ROOT/'disproof/four_mark_priority.tsv').open('w',newline='') as stream:
        out = csv.writer(stream,delimiter='\t',lineterminator='\n')
        out.writerow(('row','open_in_best_model','model','open_factor_ids','known_genera'))
        for count,key,candidates in ranking(rows,models,excluded):
            if count is None:
                out.writerow((key,'unknown','','',''))
                continue
            _,path,_,open_ids = candidates[0]
            out.writerow((key,count,path,';'.join(open_ids),';'.join(genera.get((key,t),'?') for t in open_ids)))


if __name__=='__main__':
    main()
