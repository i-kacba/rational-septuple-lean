"""Normalize one exact plane factor by correcting its bidegree genus at every singular fibre."""
import json
import sys
from four_genus import get_genus

axis, group, factor = sys.argv[1:]
with open(f'five_surface_plane_{axis}.jsonl') as stream:
    rec = list(map(json.loads, stream))[int(group)]
f = rec['factors'][int(factor)]
assert f['guard'] is None
print(json.dumps({k:rec[k] for k in ('axis','value','row','sign')} | {'index':int(factor)+1, 'genus':get_genus(f['f'].replace('x','k').replace('y','r'))}), flush=True)
