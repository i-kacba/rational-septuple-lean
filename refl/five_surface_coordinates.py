"""Probe physical coordinate slices with the census Vieta/elimination implementation."""
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from five_mark_surface_fibres import probe


if __name__ == '__main__':
    rows=json.loads(Path('five_surface_rows.json').read_text())
    jobs=[]
    for key, row in rows.items():
        if any(mark=='595' for mark in key.split(',')):continue
        blocks=[set(b) for _,b in row]
        for i in ((0,6) if len(sys.argv)==1 else [max(range(7), key=lambda j:sum(j in b for b in blocks))]):
            labels=sorted(set(range(7))-{i},key=lambda j:(-sum(j in b for b in blocks),j))[:2]
            jobs.append((tuple(map(int,key.split(','))),1009,i,(0 if len(sys.argv)>1 else 2),tuple(f'x{j}' for j in labels),False,(30 if len(sys.argv)>1 else 18)))
    with ProcessPoolExecutor(max_workers=2) as pool:
        for rec in pool.map(probe,jobs):
            print(json.dumps(rec),flush=True)
