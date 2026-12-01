"""Census of five distinct ordinary marks with nonnegative nominal D and strict C=0."""
from array import array
from collections import Counter
import csv
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory

from superpositions import ALL_MARKS, ALL_PERMS, GROUPS, IDS, V, VSET, atom, bit, inspect, transform

HERE = Path(__file__).resolve().parent
REFL = HERE.parent / "refl"
sys.path.insert(0, str(REFL))
sys.path.insert(0, str(HERE.parent/"disproof"))
from exceptional_marks import masks
from exceptional_reflection import forces, mat_cost
from exceptional_ledger import two_possible
from structural_incidence import incidence

MARKS = ALL_MARKS[:IDS[GROUPS["S"][0]]]


@lru_cache(maxsize=1)
def read_pruning(path, _revision):
    with path.open() as stream:
        return {tuple(map(int,row["configuration"].split(","))):row
                for row in csv.DictReader(stream,delimiter="\t")}


def live_pruning(path=HERE/"five_mark_pruned.tsv"):
    try:
        stat = path.stat()
    except FileNotFoundError:
        return {}
    # The proof publisher replaces the TSV atomically. An inode change also
    # invalidates the cache when the new file has the same size and timestamp.
    revision = (stat.st_dev,stat.st_ino,stat.st_size,stat.st_mtime_ns,stat.st_ctime_ns)
    return read_pruning(path,revision)


def publish_configurations(rows):
    dest = HERE/"five_mark_configs.tsv"
    with NamedTemporaryFile("w", dir=HERE, delete=False) as stream:
        out = csv.writer(stream,delimiter="\t",lineterminator="\n")
        out.writerow(("configuration","marks","nominal D","C","census_exclusion"))
        for row in rows:
            key = row["key"]
            out.writerow((",".join(map(str,key)),json.dumps([ALL_MARKS[i] for i in key],separators=(",",":")),
                          row["D"],row["C"],row["excluded"] or ""))
        tmp = Path(stream.name)
    tmp.chmod(0o644)
    tmp.replace(dest)


def r5_mask(block):
    return bit(*sorted(VSET - set(block)))


def native_candidates():
    four = {block: 1 << i for i, (_, block) in enumerate(GROUPS["4"])}
    triangles = [sum(bit(*edge) for edge in combinations(t, 2)) for t in combinations(V, 3)]
    data = [[len(MARKS), len(ALL_PERMS), len(triangles)], triangles]
    for mark in MARKS:
        r4, r5, _, _ = atom(mark)
        relations = masks(mark)
        data.append([mark[0], IDS[GROUPS[mark[0]][0]], sum(four[b] for b in r4),
                     sum(r5_mask(b) for b in r5), bit(*mark[1]) if mark[0]=="Z" else 0,
                     len(relations), *relations])
    with TemporaryDirectory(dir=HERE) as temporary:
        directory = Path(temporary)
        exe = directory/"orbits"
        subprocess.run(["c++","-O3","-std=c++20",str(HERE/"five_mark_orbits.cpp"),"-o",str(exe)],check=True)
        action = directory/"action.bin"
        with action.open("wb") as stream:
            for perm in ALL_PERMS:
                array("H",(IDS[transform(mark,perm)] for mark in MARKS)).tofile(stream)
        payload = "".join(" ".join(map(str,row))+"\n" for row in data)
        raw = subprocess.check_output([str(exe),str(action)],input=payload,text=True)
    return [tuple(map(int,line.split())) for line in raw.splitlines()]


def empty_subrows():
    records = json.loads((REFL/"four_empty.json").read_text())
    sources = {tuple(map(int,key.split(","))):"FourEmpty "+key for key in records}
    # The seven complete reflection obstructions listed in refl/REPORT.md.
    mirror = ("560,586,613","560,586,614","565,582,614","565,611,613",
              "581,601,603","581,601,608","581,602,604")
    for key in mirror:
        sources[(IDS[GROUPS["F"][0]],*map(int,key.split(",")))] = "MirrorPlacement "+key
    return {tuple(sorted(IDS[transform(ALL_MARKS[i],p)] for i in row)): reason
            for row,reason in sources.items() for p in ALL_PERMS}


def obstruction(key, row, r4, r5, empty):
    for sub in combinations(key, 4):
        if sub in empty:
            return empty[sub]
    if any(sum(set(block) < set(other) for other in r5)>=2 for block in r4):
        return "FourEmpty.no_two_nonzero_fifths"
    if row[0][0]=="F":
        key = (key[0],*forces(key[1:]))
        r5 = {ALL_MARKS[i][1] for i in key[1:] if ALL_MARKS[i][0]=="5"}
    graph = [set() for _ in V]
    for block in r5:
        i,j = VSET-set(block)
        graph[i].add(j)
        graph[j].add(i)
    if any(len(graph[i]&graph[j])>=3 for i,j in combinations(V,2)):
        return "QuintupleIncidence.no_K23"
    if max(map(len,graph))>4:
        return "QuintupleIncidence.at_most_four_omissions"
    if len(r5)>9 or sum(comb(len(neighbors),3) for neighbors in graph)>6:
        return "QuintupleGraphBounds.bounds"
    boards = {VSET-{mark[1],*mark[2]} for mark in row if mark[0]=="P"}
    if len(boards)>15:
        return "QuintupleGraphBounds.board_bound"
    if row[0][0]=="F":
        if max(map(len,graph))>=3:
            return "Dyadic.no_rational_reflected_DKMS"
        if any(len(graph[i]&graph[j])>=2 for i,j in combinations(V,2)):
            return "Dyadic.no_rational_reflected_four_cycle"
        if row[-1][0]!="Z" and not two_possible({"implied":key[1:]}):
            return "Reflected dyadic placement"
    proof = next(incidence(",".join(map(str,key))),None)
    if proof:
        return "Disproof."+proof[0]
    return None


def census():
    empty = empty_subrows()
    result = []
    for *ids,dim in native_candidates():
        key = tuple(ids)
        row = tuple(ALL_MARKS[i] for i in key)
        if row[0][0]=="F" and row[-1][0]!="Z" and mat_cost(forces(key[1:]),False)!=0:
            continue
        r4,r5 = (set().union(*(atom(m)[j] for m in row)) for j in (0,1))
        info = inspect(row)
        if not isinstance(info,str):
            assert info[0]==dim, (key,info)
            if row[0][0]!="F":
                assert info[1]==0, (key,info)
        reason = obstruction(key,row,r4,r5,empty)
        if reason is None and isinstance(info,str):
            reason = ("Reflected zero-pair chart has at most two regular marks"
                      if info=="separate normalized zero-reflection chart" else info)
        result.append(dict(key=key,D=dim,C=0,kinds="".join(m[0] for m in row),excluded=reason))
    result.sort(key=lambda r:(r["D"],r["key"]))
    with NamedTemporaryFile("w", dir=HERE, delete=False) as stream:
        stream.write(json.dumps(result,indent=1)+"\n")
        tmp = Path(stream.name)
    tmp.chmod(0o644)
    tmp.replace(HERE/"five_mark_census.json")
    publish_configurations(result)
    print("C=0 orbits",Counter(r["D"] for r in result),flush=True)
    print("Retained",Counter((r["D"],r["kinds"]) for r in result if not r["excluded"]),flush=True)
    print("Excluded",Counter(r["excluded"] for r in result if r["excluded"]),flush=True)


if __name__=="__main__":
    census()
