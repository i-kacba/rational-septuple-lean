"""Use the existing affine and weighted Newton searches on this half of the roster."""
import json
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from five_mark_surface_padic import affine, weighted_row

if __name__=='__main__':
    rows=[r['row'] for r in map(json.loads,Path('five_surface_places.jsonl').read_text().splitlines()) if not r['place']]
    for k in rows:
        key=tuple(map(int,k.split(',')))
        for p,depth in ((3,5),(2,8)):
            rec=affine((key,p,depth))
            print(json.dumps(rec),flush=True)
            if p==2 and rec['status']!='point':
                print(json.dumps(weighted_row(key)),flush=True)
