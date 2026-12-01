"""R4/R3 regular-extension closure on every sextuple produced by dkp2.py (quintuple + ext)."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import closure
n = 0; hits = 0; seen = set()
fo = open(sys.argv[2], "w")
for l in open(sys.argv[1]):
    r = json.loads(l)
    for q in r.get("quintuples", []):
        for e in q["exts"]:
            S = q["quint"] + [e]
            k = frozenset(x.lstrip('-') for x in S)
            if k in seen: continue
            seen.add(k); n += 1
            res = closure.process({"src": f"dkp_u={r['u']}_t1={q['t1']}", "set": S})
            if res["hits"]:
                hits += 1; fo.write(json.dumps(res) + "\n"); fo.flush()
                for h in res["hits"]:
                    print(res["src"], h["d"][:50], h["ncompat"], h["clique"], "ALM" if "almost" in h else "", "SEPT" if "SEPTUPLE" in h else "", flush=True)
print("sextuples", n, "with hits", hits)
