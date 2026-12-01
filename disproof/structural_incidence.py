"""Replay the Round 9 mark and graph census. Run with Python from any directory."""
from collections import Counter
import csv
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "regconf"))
from superpositions import ALL_MARKS, V, VSET, atom, graph5, pairings
from quintuple_graphs import BITS, census, graph, valid

def digits(labels):
    return "".join(map(str, sorted(labels)))

def link_hits(fours):
    for pair in combinations(V, 2):
        links = [tuple(sorted(b-set(pair))) for b in fours if set(pair) <= b]
        adj = graph(links)
        for triple in combinations(sorted(VSET-set(pair)), 3):
            if all(y in adj[x] for x, y in combinations(triple, 2)) and sum(set(triple) <= b for b in fours) >= 2:
                yield 'no_triangle_two_fourths', f'{digits(pair)} / {digits(triple)}'
        for size in (4, 5):
            if len(links) < size:
                continue
            for subset in combinations(sorted(VSET-set(pair)), size):
                for tail in permutations(subset[1:]):
                    cycle = (subset[0],) + tail
                    if tail[0] < tail[-1] and all(cycle[(k+1) % size] in adj[x] for k, x in enumerate(cycle)):
                        yield ("no_link_four_cycle" if size == 4 else "no_link_five_cycle"), f"{digits(pair)} / {''.join(map(str, cycle))}"
                        break

def incidence(ids):
    marks = [ALL_MARKS[int(i)] for i in ids.split(",")]
    fours, fives = (set().union(*(set(map(frozenset, atom(m)[i])) for m in marks)) for i in (0, 1))
    zeros = [frozenset(m[1]) for m in marks if m[0] == "Z"]
    g = graph5(fives)
    for i, j in combinations(V, 2):
        common = g[i] & g[j]
        if len(common) >= 3:
            yield "no_K23", f"{i}{j} / {digits(common)}"
        if j in g[i] and common:
            yield "no_three_regular_fifths", f"{i}{j} / {digits(common)}"
    for i in V:
        if len(g[i]) > 4:
            yield "at_most_four_omissions", f"{i} / {digits(g[i])}"
        for leaves in combinations(sorted(g[i]), 4):
            if frozenset(leaves) in fours:
                yield "no_regular_four_leaves", f"{i} / {digits(leaves)}"
    for board in sorted(fours, key=digits):
        ext = [next(iter(b-board)) for b in fives if board < b]
        if len(ext) >= 2:
            yield "no_regular_siblings", f"{digits(board)} / {digits(ext)}"
    for five in combinations(V, 5):
        if sum(b <= set(five) for b in fours) >= 4:
            yield "no_four_in_five", digits(five)
    yield from link_hits(fours)
    boards = {}
    for mark in marks:
        if mark[0] == "P":
            _, spare, ends, matching = mark
            b = VSET - {spare, *ends}
            if b in boards and boards[b] != matching:
                yield "unique_piezas_matching", digits(b)
            boards[b] = matching
    for z in zeros:
        z4 = [b for b in fours if z <= b]
        z5 = [b for b in fives if z <= b]
        if any(b < f for b in z4 for f in z5):
            yield "zero_regular_block", digits(z)
        if any(len(x & y) >= 4 for x, y in combinations(z5, 2)):
            yield "zero_pair_unique", digits(z)
        if len(z4) >= 2 and len(z5) >= 2:
            yield "no_two_fours_two_fives", digits(z)

def read_tsv(name):
    with (ROOT / name).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))

def row_census():
    priority = {row["row"] for row in read_tsv("disproof/four_mark_priority.tsv")}
    assert len(priority) == 342
    out = []
    for path, key in [("refl/exceptional_loci.tsv", "key"), ("regconf/superpositions_table.tsv", "IDs")]:
        for row in read_tsv(path):
            hits = {}
            for lemma, witness in incidence(row[key]):
                hits.setdefault(lemma, witness)
            for lemma, witness in sorted(hits.items()):
                out.append((row.get("family", "regconf"), row[key], lemma, witness,
                            int(row.get("family") == "four marks" and row[key] in priority)))
    return out

def eligible_wedges(adj):
    total = 0
    for i, neighbors in enumerate(adj):
        for x, y in combinations(neighbors, 2):
            def compatible(pair):
                a, b = pair
                return ((a in neighbors) + (b in neighbors) + (a in adj[b])) <= 1
            if any(all(map(compatible, m)) for m in pairings(sorted(VSET - {i, x, y}))):
                total += 1
    return total

def graph_census():
    ordinary = [tuple(e for e, bit in BITS.items() if mask & bit) for mask in census()]
    # The published antipodal branch of this log lists every representative, including the empty graph.
    lines = (ROOT / "regconf/quintuple_graphs.log").read_text().splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("antipodal ["))
    end = next(i for i, line in enumerate(lines) if line.startswith("antipodal |v2|"))
    antipodal = [tuple(tuple(map(int, e)) for e in line.split()) for line in lines[start+1:end]]
    for family, graphs in [("ordinary", ordinary), ("antipodal", antipodal),
                            ("antipodal |v2|=1", [e for e in antipodal if valid(e, True, unit2=True)]),
                            ("antipodal v2=0", [e for e in antipodal if valid(e, True, unit=True)])]:
        counts, maxima = Counter(), (0, 0, 0, 0)
        for edges in graphs:
            adj = graph(edges)
            assert all(not (adj[i] & adj[j]) for i, j in edges)
            k23 = any(len(adj[i] & adj[j]) > 2 for i, j in combinations(V, 2))
            degree5 = max(map(len, adj)) > 4
            counts["K23"] += k23
            counts["degree5"] += degree5
            counts["both"] += k23 and degree5
            if not (k23 or degree5):
                counts["survivors"] += 1
                totals = len(edges), sum(comb(len(n), 3) for n in adj), sum(comb(len(n), 2) for n in adj), eligible_wedges(adj)
                maxima = tuple(map(max, zip(maxima, totals)))
        print(family, len(graphs), dict(counts), "max (edges, stars, wedges, eligible wedges)", maxima)
    anchored = (ROOT / "regconf/anchored.log").read_text().splitlines()
    two_two = [line for line in anchored if len(line.split("|")[0].split()) == 3 and
               len(line.split("|")[1].split()) == 2]
    print("anchored two-four/two-five patterns", len(two_two), "of", len(anchored),
          "prior status", dict(Counter(line.split("|")[-1].strip() for line in two_two)))

def quadruple_graph_census():
    from quadruple_graphs import census as quad_census, blocks_from_mask, fast_exclusions
    for k, masks in enumerate(quad_census()):
        counter = Counter()
        for mask in sorted(masks):
            blocks = blocks_from_mask(mask)
            hits = {name for name, witness in link_hits([frozenset(b) for b in blocks])}
            assert bool(hits) == (not fast_exclusions(blocks))
            counter.update(hits)
            counter['excluded'] += bool(hits)
        print('regular-four orbits', k, len(masks), dict(counter), flush=True)

if __name__ == "__main__":
    rows = row_census()
    with (ROOT / "disproof/structural_incidence.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("family", "key", "theorem", "witness", "in_342"))
        w.writerows(rows)
    print("Mark applications", sorted(Counter((a,c) for a,b,c,d,e in rows).items()))
    print("Distinct rows", Counter(a for a,b in {(a,b) for a,b,*_ in rows}))
    print("Distinct rows in 342", len({b for a,b,c,d,e in rows if e}))
    graph_census()
    quadruple_graph_census()
