"""Publish one certified structural exclusion per orbit, recording Lean and hybrid proofs separately."""
from collections import Counter
from itertools import combinations, permutations
import json
from round11_five_marks import append_rows

from structural_incidence import ROOT, ALL_MARKS, VSET, atom, graph5, incidence

REG = ROOT / "regconf"
MODULES = {
    "QuintupleIncidence": ["no_K23", "no_regular_siblings", "no_three_regular_fifths",
                          "zero_regular_block", "zero_pair_unique", "at_most_four_omissions"],
    "RegularFourLinks": ["no_four_in_five", "no_link_four_cycle", "no_link_five_cycle",
                        "no_triangle_two_fourths", "unique_piezas_matching"],
    "ZeroPairIncidence": ["no_two_fours_two_fives"],
    "FourOmissionBoard": ["no_regular_four_leaves"],
    "RegularFourHexagon": ["no_hexagon"],
    "FourOmissionZero": ["no_zero_common_anchor"],
    "Elliptic66Descent": ["no_four_omission_mark"],
    "FiveMarkIncidence": ["zero_four_matching", "zero_four_rectangle", "no_three_fourths"],
}
OWNER = {name: module for module, names in MODULES.items() for name in names}

def hexagons():
    for six in combinations(sorted(VSET), 6):
        for tail in permutations(six[1:]):
            if tail[0] < tail[-1]:
                cycle = (six[0], *tail)
                yield frozenset(frozenset(six) - {x, y}
                                for x, y in zip(cycle, cycle[1:] + cycle[:1]))


HEXAGONS = tuple(hexagons())


def blocks(ids):
    marks = [ALL_MARKS[i] for i in ids]
    fours = {frozenset(b) for mark in marks for b in atom(mark)[0]}
    fives = {frozenset(b) for mark in marks for b in atom(mark)[1]}
    zeros = [frozenset(m[1]) for m in marks if m[0] == "Z"]
    return fours, graph5(fives), zeros


def new_patterns(fours, graph, zeros):
    if len(fours) >= 6 and any(hexagon <= fours for hexagon in HEXAGONS):
        yield "no_hexagon"
    for zero in zeros:
        for i in zero:
            if len(graph[i] - zero) >= 4:
                yield "no_zero_common_anchor"
        pairs = [b-zero for b in fours if zero < b]
        for a,b in combinations(pairs,2):
            if a & b:
                yield "zero_four_matching"
            elif a | b in fours:
                yield "zero_four_rectangle"
    fourths = Counter(t for f in fours for t in combinations(sorted(f),3))
    if any(n >= 3 for n in fourths.values()):
        yield "no_three_fourths"

def conductor_66(fours, graph):
    return any(center not in four and len(four & set(leaves)) == 3
               for center, adjacent in enumerate(graph) for leaves in combinations(adjacent,4)
               for four in fours)


def publish():
    records = json.loads((REG/"five_mark_census.json").read_text())
    out = []
    counts = Counter()
    for rec in records:
        ids = rec["key"]
        key = ",".join(map(str, ids))
        # Direct instances include the regular fours and fives induced by each board.
        earlier = sorted({lemma for lemma,_ in incidence(key)})
        fours, graph, zeros = blocks(ids)
        candidates = list(new_patterns(fours, graph, zeros))
        # Prefer specific hypotheses when the bound on anchored fours and fives
        # can already be decided by their matching or containment.
        if len(earlier)>1 and "no_two_fours_two_fives" in earlier:
            earlier.remove("no_two_fours_two_fives")
        if "zero_four_matching" in candidates and earlier == ["no_two_fours_two_fives"]:
            earlier = []
        proofs = earlier + candidates
        if not proofs and not rec["excluded"] and conductor_66(fours, graph):
            proofs = ["no_four_omission_mark"]
        if not proofs:
            continue
        name = proofs[0]
        module = OWNER[name]
        out.append((key, module+"."+name, "lean/Disproof/"+module+".lean", "lean"))
        counts[bool(rec["excluded"]),name] += 1
    dest = REG/"five_mark_pruned.tsv"
    append_rows(out,dest)
    print("Census rows",len(records),"manifest rows",len(out))
    for (prior,lemma),n in sorted(counts.items()):
        print("already-excluded" if prior else "new-to-census",lemma,n)

if __name__=="__main__":
    publish()
