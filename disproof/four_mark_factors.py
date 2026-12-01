"""Ordinary Frobenius constraints on the certified four-mark plane images."""
from hashlib import sha256
import json
from pathlib import Path
from cypari2 import Pari, PariError
from mirror_scan import integral, toric_factors
from cartier_factors import subset_sums

ROOT = Path(__file__).resolve().parents[1]
REFL = ROOT / 'refl'

def load(path):
    return json.loads(path.read_text())

def images():
    models = {}
    ordinary = load(REFL/'four_branch.json')
    for path in sorted(REFL.glob('four_plane_None_*.json')):
        for key,row in load(path).items():
            if key not in ordinary: continue
            for _,f in row['factors']:
                tag = sha256(f.encode()).hexdigest()[:16]
                if tag in ordinary[key]:
                    genus = load(REFL/'four_genera'/f'{tag}.json')
                    if not genus['exact']: continue
                    models[tag] = (f,genus['low'])
    for path in sorted((REFL/'four_low_batch').glob('*/geometry.json')):
        row = path.parent
        if not (row/'ordinary.json').is_file(): continue
        for tag in load(row/'ordinary.json'):
            genus = load(path)[tag]['genus']
            if not genus['exact']: continue
            models[tag] = (load(row/'model.json')['forms'][tag],genus['low'])
    for kind in ('diagonal','swap','quotient'):
        for tag,rec in load(REFL/f'four_{kind}.json').items():
            assert rec['genus']['exact']
            models[tag+'-'+kind] = (rec['F'],rec['genus']['low'])
    return models

def constraints():
    par=Pari(); par.default('nbthreads',1); par.allocatemem(64<<20,512<<20,silent=True)
    k,r=par('k'),par('r')
    skip = {'a14f69d834d85649','7f50c6f961db02eb'}
    for tag,(f,g) in sorted(images().items(),key=lambda item:(item[1][1],item[0])):
        if tag.split('-')[0] in skip:continue
        F=par(f); possible=set(range(1,g)); witnesses=[]
        for p in (11,13,17,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            if not (integral(par,F,k,r,p) or integral(par,F,r,k,p)): continue
            try: parts = toric_factors(par,F,k,r,p)
            except PariError as exc:
                if 'stack overflows' not in str(exc):raise
                continue
            if sum(parts)!=g:continue
            new=possible & subset_sums(parts)
            if new!=possible:witnesses.append([p,parts]);possible=new
            if not possible:break
        print(json.dumps([tag,g,witnesses,sorted(possible)]),flush=True)

if __name__=='__main__':constraints()
