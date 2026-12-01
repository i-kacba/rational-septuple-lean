"""Screen the last open plane in each fully factored row for rational factors of dimensions 1 to 4."""
import csv
import json
from collections import defaultdict
from pathlib import Path

from sympy import primerange

from four_mark_factors import ROOT, REFL, load, integral, toric_factors, subset_sums, Pari, PariError


def main():
    archived = {tag:(g,w,d) for tag,g,w,d in map(json.loads,(ROOT/'disproof/four_mark_factors.jsonl').read_text().splitlines())}
    from four_low_queue import component_exclusions
    with (REFL/'exceptional_loci.tsv').open() as stream:
        excluded = {r['key']:component_exclusions(r) for r in csv.DictReader(stream,delimiter='\t') if r['family']=='four marks'}
    with (REFL/'four_pool_factors.tsv').open() as stream:
        rows = defaultdict(list)
        for r in csv.DictReader(stream,delimiter='\t'):
            if r['ordinary_rational_status']=='open' and r['factor_id'] not in excluded[r['row']]:
                rows[r['row']].append(r)
    par = Pari()
    par.default('nbthreads',1)
    par.allocatemem(48<<20,384<<20,silent=True)
    results = {}
    for key, entries in rows.items():
        if len(entries)!=1:
            continue
        rec, = entries
        tag, genus = rec['factor_id'], rec['plane_genus']
        if rec['projection_chart']!='Piezas (k,r)' or not genus.isdecimal():
            continue
        g = int(genus)
        dims = set(range(1,min(5,g)))
        old = archived.get(tag)
        if old:
            assert old[0]==g
            dims.intersection_update(old[2])
        path = REFL/'four_low_batch'/key/'model.json'
        if path.exists() and tag in load(path)['forms']:
            form = load(path)['forms'][tag]
        else:
            source = next((s for s in rec['sources'].split(' | ') if '../regconf/' in s and '/model.json#' in s),None)
            if not source:
                if dims:
                    continue
                form = None
            else:
                name,index = source.rsplit('#',1)
                form = load(REFL/name)['factors'][int(index)]
        cert = []
        if dims:
            f = par(form)
            k,r = map(par,('k','r'))
            end = 150 if tag in ('1bd86387c98e3576','8c38021b16f3b1ac') else 60
            for p in ([59,139] if tag=='053dac9107a232a1' else primerange(5,end)):
                p = int(p)
                if not (integral(par,f,k,r,p) or integral(par,f,r,k,p)):
                    continue
                roots = []
                try:
                    parts = toric_factors(par,f,k,r,p,linear_roots=roots)
                except PariError as ex:
                    if 'stack overflows' not in str(ex):
                        raise
                    continue
                if sum(parts)!=g:
                    continue
                allowed = dims.intersection(subset_sums(parts))
                if all(min(a,p-a)**2>4*p for a in roots):
                    allowed.discard(1)
                if allowed!=dims:
                    cert.append(dict(prime=p,degrees=parts,linear_roots=roots))
                    dims = allowed
                if not dims:
                    break
        results[key] = dict(factor_id=tag,genus=g,previous=old[1] if old else [],
                            new_reductions=cert,remaining_dimensions=sorted(dims))
        print(key,tag,sorted(dims),cert,flush=True)
    (ROOT/'disproof/four_mark_singletons.json').write_text(json.dumps(results,indent=1)+'\n')


if __name__=='__main__':
    main()
