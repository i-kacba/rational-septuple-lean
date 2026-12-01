import re, json, sys
sys.path.insert(0, '.')
from dt import *
out = open("seeds_rathbun.jsonl", "w"); n = 0; bad = 0
for line in open("data_rathbun/2001.sextuples.txt"):
    m = re.match(r"\((\d+)\)\s*\[([^\]]*)\]", line.strip())
    if not m: continue
    els = [x.strip() for x in m.group(2).split(",")]
    S = [mpq(x) for x in els]
    if not is_tuple(S): bad += 1; continue
    out.write(json.dumps({"src": f"rathbun_{m.group(1)}", "set": [str(x) for x in S]}) + "\n"); n += 1
print("sextuples", n, "bad", bad)
