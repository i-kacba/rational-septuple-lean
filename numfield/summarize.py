"""Summarize rows/*_orbits.json (+ *_perm.json) into orbits_table.tsv and a markdown table (run from numfield/)."""
import json
from collections import Counter
from pathlib import Path

keys = [l.strip() for l in Path("keys.txt").read_text().splitlines() if l.strip()]
tsv = ["key\torbit_degree\tordinary\tdegenerate\tt_square\t1+t_square\textra_rank\tsquare_class_method"
       "\tL_degree\tset_field_degree\tstabilizer\ty_degrees"]
md = ["| Configuration | Points (chart) | Ordinary orbit degrees | Degenerate orbit degrees | min `[L:Q]` | min set field | Nontrivial stabilizers |",
      "|---|---:|---|---|---:|---:|---|"]
agg = Counter()
best = []
missing = []
for key in keys:
    stem = "rows/row_" + key.replace(",", "_")
    po, pp = Path(stem + "_orbits.json"), Path(stem + "_perm.json")
    if not po.exists():
        missing.append(key)
        continue
    rec = json.loads(po.read_text())
    perm = json.loads(pp.read_text())["orbits"] if pp.exists() else []
    agg["rows"] += 1
    ords, degs, Ls, sets, stabs = [], [], [], [], []
    pi = iter(perm)
    for o in sorted(rec["orbits"], key=lambda o: o["degree"]):
        n = o["degree"]
        agg["points"] += n
        if not o["ordinary"]:
            agg["degenerate_orbits"] += 1
            agg["degenerate_points"] += n
            degs.append(n)
            d = o["degenerate"]
            tsv.append(f"{key}\t{n}\tno\t{' '.join(d) if isinstance(d, list) else d}\t\t\t\t\t\t\t\t")
            continue
        g = next((x for x in perm if x["degree"] == n and not x.get("_used")), None)
        if g:
            g["_used"] = True
        agg["ordinary_orbits"] += 1
        agg["ordinary_points"] += n
        agg[f"extra_rank={o['extra_rank_from_radicands']}"] += 1
        agg[o.get("square_class_method", "exact (nfroots)")] += 1
        ords.append(n)
        Ls.append(o["L_degree_over_Q"])
        sd = g["set_field_degree"] if g else None
        st = [p for p in (g["stabilizer_perms"] if g else []) if p != list(range(7))]
        if sd:
            sets.append(sd)
        if st:
            stabs.append(f"{n}: " + " ".join("(" + ",".join(map(str, p)) + ")" for p in st))
        tsv.append("\t".join(map(str, [key, n, "yes", "", o["t_square"], o["one_plus_t_square"],
                                       o["extra_rank_from_radicands"], o.get("square_class_method", "exact"),
                                       o["L_degree_over_Q"], sd, st, o["y_degrees"]])))
        best.append((o["L_degree_over_Q"], key, n, sd))
    total = sum(o["degree"] for o in rec["orbits"])
    md.append(f"| `{key}` | {2*total} | {', '.join(map(str, ords)) or '—'} | {', '.join(map(str, degs)) or '—'} | "
              f"{min(Ls) if Ls else '—'} | {min(sets) if sets else '—'} | {'; '.join(stabs) or '—'} |")
Path("orbits_table.tsv").write_text("\n".join(tsv) + "\n")
Path("orbits_table.md").write_text("\n".join(md) + "\n")
print(dict(agg))
print("missing rows:", missing)
best.sort()
print("smallest [L:Q]:", best[:6])
