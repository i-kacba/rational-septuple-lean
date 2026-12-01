"""Transfer equivalent four-mark curve certificates and publish the five-mark table."""
import csv
from collections import Counter
from itertools import combinations
import json

from five_mark_census import HERE, REFL, live_pruning
from five_mark_triage import read_triage
from exceptional_four_real import equations
from superpositions import ALL_MARKS, canonical


def key_string(ids):
    return ",".join(map(str,ids))


def positive_rows(census, pruned):
    result = {}
    for row in census:
        if row["excluded"] or tuple(row["key"]) in pruned or row["D"]==0:
            continue
        key = key_string(row["key"])
        if row["D"]>=2:
            result[key] = {"outcome":"Every nonempty component has dimension at least two by the height theorem."}
            continue
        eq = set(equations(row["key"]))
        primary = ALL_MARKS[row["key"][0]]
        assert primary[0]=="D" and sum(ALL_MARKS[i][0]=="D" for i in row["key"])==3
        spare = primary[1]
        assert sum(kind=="R" and len(b)==5 and spare not in b for kind,b in eq)==4
        assert any(kind=="R" and spare in b for kind,b in eq)
        equivalent = {key_string(canonical(tuple(ALL_MARKS[i] for i in sub)))
                      for sub in combinations(row["key"],4) if set(equations(sub))==eq}
        models = []
        for rep in sorted(equivalent):
            file = REFL/"four_low_batch"/rep/"dkms_result.json"
            if not file.exists():
                continue
            data = json.loads(file.read_text())
            assert not data["hits"]
            guarded = ("ordinary chart guard","no admissible rational constant",
                       "generic guard and exceptional fibres","ledger exclusion")
            open_factors = {ident:rec for ident,rec in data["factors"].items()
                            if rec["method"] not in guarded}
            if all("height" in rec and rec.get("genus",{}).get("abs_certificate")
                   for rec in open_factors.values()):
                models.append(dict(rep=rep,path=str(file.relative_to(REFL)),factors=open_factors))
        if not models:
            result[key] = {"outcome":"Equivalent four-mark system without a complete curve inventory.",
                           "equivalent":sorted(equivalent)}
            continue
        best = max(models,key=lambda m:min((r["genus"]["low"] for r in m["factors"].values()),
                                         default=1000000))
        factors = best["factors"]
        g = min((v["genus"]["low"] for v in factors.values()),default=None)
        height = min((v["height"] for v in factors.values()), default=None)
        outcome = ("All-height ordinary exclusion" if g is None else
                   f"Surviving plane genus ≥ {g}. Existing search H(r) ≤ {height:,} found no ordinary lift.")
        result[key] = dict(outcome=outcome,rep=best["rep"],source=best["path"],
                           equivalent=sorted(equivalent),genus_lower=g,height=height)
    return result


def publish():
    census = json.loads((HERE/"five_mark_census.json").read_text())
    pruned = live_pruning()
    positive = positive_rows(census,pruned)
    exact = {}
    paths = sorted(HERE.glob("five_mark_exact*.jsonl"))+[HERE/"five_mark_pilot.jsonl"]
    for path in paths:
        if not path.exists():
            continue
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if row["status"]=="pruned":
                continue
            key = key_string(row["key"])
            score = (row["status"]=="complete","rational" in row,"distinct" in row,
                     "degree" in row,"dimension" in row,"dimension_lower" in row,row["status"]!="timeout")
            if key not in exact or score>exact[key][0]:
                exact[key] = score,row,path.name
    names = ("configuration","nominal D","C","actual dimension","degree",
             "geometric points","rational points","outcome","source")
    all_rows = []
    completed = []
    statuses = Counter()
    new_proofs = Counter()
    new_kinds = Counter()
    earlier_proofs = Counter()
    for row in census:
        key = key_string(row["key"])
        lead = [key,row["D"],row["C"]]
        proof = pruned.get(tuple(row["key"]))
        if row["excluded"]:
            entry = [*lead,"","","","",row["excluded"],"five_mark_census.json"]
            statuses["excluded before solving"] += 1
            if proof:
                earlier_proofs[proof["lemma"]] += 1
        elif proof:
            kind = proof.get("kind") or "lean"
            label = proof["lemma"]
            if kind=="hybrid" and not label.startswith("hybrid:"):
                label += " (hybrid)"
            entry = [*lead,"","","","",label,"../"+proof["lean_file"]]
            statuses["excluded by proof manifest"] += 1
            new_proofs[proof["lemma"]] += 1
            new_kinds[kind] += 1
        elif row["D"]>0:
            rec = positive[key]
            source = "../refl/"+rec["source"] if "source" in rec else ""
            entry = [*lead,"","","","",rec["outcome"],source]
            if row["D"]==1:
                completed.append(entry)
        elif key in exact:
            _,a,source = exact[key]
            n = len(a["rational"]) if "rational" in a else ""
            text = a["status"]
            if text=="complete":
                text = ("Empty guarded chart" if a["dimension"]<0 else
                        "Checked all rational lifts" if a["dimension"]==0 else
                        "Positive geometric dimension")
                if a["dimension"]==0 and n==0:
                    text = "No rational point in chart"
            if text=="partial" and n==0:
                text = "No rational point in chart. Geometric counts pending."
            if a.get("dimension_lower"):
                rep = key_string(a["inherited_row"])
                text = f"Guarded dimension ≥ {a['dimension_lower']}. Same system as mirror row {rep}."
            entry = [*lead,a.get("dimension",""),a.get("degree",""),a.get("distinct",""),n,
                     text,source]
            statuses[a["status"] if a["status"]!="complete" else text] += 1
            if a["status"]=="complete":
                completed.append(entry)
        else:
            entry = [*lead,"","","","","Exact solve pending",""]
            statuses["Exact solve pending"] += 1
        all_rows.append(entry)
    with (HERE/"five_mark_table.tsv").open("w") as stream:
        out = csv.writer(stream,delimiter="\t",lineterminator="\n")
        out.writerow(names)
        out.writerows(all_rows)
    (HERE/"five_mark_positive.json").write_text(json.dumps(positive,indent=1)+"\n")
    print("Census",Counter((r["D"],bool(r["excluded"])) for r in census),flush=True)
    print("Exact accounting",dict(statuses),flush=True)
    total = sum(v for k,v in statuses.items() if not k.startswith("excluded "))
    finite = sum(statuses[k] for k in ("Empty guarded chart","Checked all rational lifts","No rational point in chart"))
    pending = statuses["Exact solve pending"]
    unresolved = ", ".join(f"{statuses[k]:,} {label}" for k,label in
                           (("timeout","timed out"),("partial","are partial"),
                            ("error","had errors"),("Positive geometric dimension","have positive geometric dimension"))
                           if statuses[k])
    breakdown = ", ".join(f"{n:,} by `{lemma}`" for lemma,n in new_proofs.most_common())
    manifest_kinds = Counter(p.get("kind") or "lean" for p in pruned.values())
    added = f"The shared proof manifest adds {sum(new_proofs.values()):,} exclusions. "
    if new_kinds['hybrid']:
        added += (f"{new_kinds['lean']:,} are kernel-checked and {new_kinds['hybrid']:,} use "
                  "Lean reductions with PARI rank or torsion data")
    else:
        added += "Lean checks all of them"
    if breakdown:
        added += f" ({breakdown})"
    if pruned and not manifest_kinds['hybrid']:
        added += f". The manifest contains {len(pruned):,} Lean-checked IDs in total"
    triangle = "RegularFourLinks.no_triangle_two_fourths"
    if earlier := earlier_proofs[triangle]:
        added += f". The incidence census already includes {earlier:,} `{triangle}` exclusions"
    triage = read_triage()
    summary = [added+".",""]
    if triage:
        classes = Counter(r["triage_class"] for r in triage.values())
        constant = sum(r["constant_positive_count"]=="true" for r in triage.values())
        summary.extend([f"The modular pass counted {len(triage):,} configurations. "
                        f"{classes['all_primes_positive']:,} were positive at every tested prime "
                        f"({constant:,} with constant counts), {classes['mixed']:,} were mixed, and "
                        f"{classes['triage_empty']:,} were marked `triage_empty`.",""])
        if removed := len(triage.keys() & pruned.keys()):
            summary.extend([f"The current proof manifest excludes {removed:,} of the modular rows.",""])
    table = [*summary,
             f"Of the {total:,} retained nominally zero-dimensional rows, {finite:,} have full chart counts, "
             f"{unresolved + ', and ' if unresolved else 'and '}{pending:,} still await a solve attempt.",
             "",
             "| Configuration | Nominal D | C | Degree | Geometric points | Rational points | Outcome |",
             "|---|---:|---:|---:|---:|---:|---|"]
    for row in completed:
        key,d,c,actual,degree,geom,rat,status,source = row
        status = f"{status} [{positive[key]['rep']}]({source})" if d==1 and source else status
        table.append("| "+" | ".join(str(x) if x!="" else "—"
                                    for x in (f"`{key}`",d,c,degree,geom,rat,status))+" |")
    shortlist = [(key_string(key),entry["triage_class"]) for key,entry in triage.items()
                 if entry["triage_class"] in ("all_primes_positive","mixed")]
    if shortlist:
        by_key = {row[0]:row for row in all_rows}
        table.extend(["","### Modular shortlist","",
                      "| Configuration | Modular result | Outcome | Degree | Geometric points | Rational points |",
                      "|---|---|---|---:|---:|---:|"])
        for key,category in sorted(shortlist,key=lambda item:(item[1],item[0])):
            _,_,_,_,degree,geom,rat,status,source = by_key[key]
            result = "All 18 primes" if category=="all_primes_positive" else "Mixed"
            if status=="timeout":
                status = "Exact solve timed out"
            status += f" [Source]({source})" if source else ""
            table.append("| "+" | ".join(str(x) if x!="" else "—"
                                        for x in (f"`{key}`",result,status,degree,geom,rat))+" |")
    path = HERE/"REPORT.md"
    text = path.read_text()
    start,end = "<!-- five-mark-table -->","<!-- /five-mark-table -->"
    if start in text:
        before,after = text.split(start,1)
        path.write_text(before+start+"\n\n"+"\n".join(table)+"\n\n"+end+after.split(end,1)[1])


if __name__=="__main__":
    publish()
