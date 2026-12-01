"""Build seed sets: known almost-septuples, known sextuples, family sextuples at small t."""
import sys, re, json, itertools
from math import gcd
sys.path.insert(0, '.')
from dt import *
from families import FAMILIES

out_known = open("seeds_known.jsonl", "w")
txt = open("../lit/skoro4.txt").read()
k = 0
for s in re.findall(r"\{([^{}]*)\}", txt):
    els = [x.strip() for x in s.split(",") if x.strip()]
    if len(els) == 7:
        k += 1
        out_known.write(json.dumps({"src": f"almost7_{k}", "set": els}) + "\n")
known6 = [
    "11/192 35/192 155/27 512/27 1235/48 180873/16",
    "19/12 33/4 52/3 60/2209 -495/24964 595/12",
    "31/84 9/7 49/12 160/21 -455/3468 7200/2023",
    "7/40 -75/56 41/70 -5376/4805 -300288/241115 165/224",
    "27/35 -35/36 1007/1260 -352/315 72765/106276 -5600/4489",
    "-8/17 85/72 -763/1224 18360/11449 4914/8993 332605/496008",
    "15/14 -16/21 7/6 -1680/3481 -910/1083 624/847",
    "75/64 -3325/4096 -12288/15625 123/100 3498523/5107600 698523/5107600",
    "3/4 -12/25 -127500/151321 -2093/2500 72512/70225 -271859133/782320900",
    "3/4 -12/25 -127500/151321 2387/2500 435252/469225 -38178413/37576900",
    "3/4 123/64 963963/222784 -2048/17161 -333333/3182656 265444352/35772361",
    "3/4 123/64 963963/222784 15872/3721 -79373/498436 3434399232/2313706201",
    "11825/2016 51200/693 9163/92160 497/990 10989/280 551/3080",
    "11825/2016 51200/693 9163/92160 497/990 10989/280 19035/9856",
    "11825/2016 51200/693 9163/92160 497/990 551/3080 17577/1760",
]
for i, s in enumerate(known6):
    S = [mpq(x) for x in s.split()]
    assert is_tuple(S), (s, missing(S))
    out_known.write(json.dumps({"src": f"known6_{i}", "set": [str(x) for x in S]}) + "\n")
# quadruples with six extensions (Gibbs): record as 4+6 for later
out_known.close()

B = int(sys.argv[1]) if len(sys.argv) > 1 else 10
out = open("seeds_fam.jsonl", "w")
n = 0
for name, f in FAMILIES.items():
    seen = set()
    for q in range(1, B + 1):
        for p in range(-B, B + 1):
            if p == 0 or gcd(p, q) != 1:
                continue
            t = mpq(p, q)
            try:
                S = f(t)
            except ZeroDivisionError:
                continue
            if not is_tuple(S):
                continue
            key = frozenset(map(abs, S))
            if key in seen:
                continue
            seen.add(key)
            out.write(json.dumps({"src": f"{name}_t={t}", "set": [str(x) for x in S]}) + "\n")
            n += 1
print("family seeds", n)
