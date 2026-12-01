"""Count guarded points of still-open five-mark systems over small prime fields."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory

from five_mark_census import HERE, live_pruning
from exceptional_four_real import equations
from superpositions import ALL_MARKS, EDGES, GROUPS, IDS

PRIMES = (17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
TRIAGE = HERE/"five_mark_triage.tsv"
FIELDS = ("configuration","primes","counts","triage_class","constant_positive_count")
SEEDS = {IDS[GROUPS[kind][0]]:i for i,kind in enumerate(("P","D","F"))}
SEED_EQUATIONS = {seed:set(equations((seed,))) for seed in SEEDS}


def read_triage():
    if not TRIAGE.exists():
        return {}
    with TRIAGE.open() as stream:
        return {tuple(map(int,row["configuration"].split(","))):row
                for row in csv.DictReader(stream,delimiter="\t")}


def open_rows():
    solved = set()
    for path in HERE.glob("five_mark_exact*.jsonl"):
        for line in path.read_text().splitlines():
            r = json.loads(line)
            if r["status"]=="complete" or "rational" in r:
                solved.add(tuple(r["key"]))
    pruned = live_pruning()
    census = json.loads((HERE/"five_mark_census.json").read_text())
    return [r for r in census if r["D"]==0 and not r["excluded"]
            and tuple(r["key"]) not in solved and tuple(r["key"]) not in pruned]


def serialize(rows):
    index = {}
    groups = []
    frequency = Counter()
    for row in rows:
        key = tuple(row["key"])
        family = SEEDS[key[0]]
        zero = next((1+EDGES.index(m[1]) for i in key if (m:=ALL_MARKS[i])[0]=="Z"),0)
        required = []
        for eq in sorted(set(equations(key))-SEED_EQUATIONS[key[0]]):
            ident = index.setdefault(eq,len(index))
            required.append(ident)
            frequency[family,zero,ident] += 1
        groups.append((family,zero,required))
    data = [(len(index),len(rows))]
    for kind,block in index:
        data.append(("P",*block[0],*block[1]) if kind=="P" else (len(block),*block))
    for family,zero,required in groups:
        ordered = sorted(required,key=lambda i:(-frequency[family,zero,i],i))
        data.append((family,zero,len(ordered),*ordered))
    return "\n".join(" ".join(map(str,line)) for line in data)+"\n"


def prime_counts(exe,p,payload,size):
    raw = subprocess.check_output([str(exe),str(p)],input=payload,text=True)
    values = tuple(map(int,raw.splitlines()))
    if len(values)!=size:
        raise ValueError(f"Expected {size} counts at {p}, received {len(values)}")
    print(p,"positive",sum(c>0 for c in values),flush=True)
    return values


def classify(counts):
    if all(counts):
        return "all_primes_positive", len(set(counts))==1
    return ("triage_empty" if counts.count(0)>=3 else "mixed"),None


def write_counts(rows,primes,columns):
    pruned = live_pruning()
    classes = Counter()
    with NamedTemporaryFile("w",dir=HERE,delete=False) as stream:
        writer = csv.writer(stream,delimiter="\t",lineterminator="\n")
        writer.writerow(FIELDS)
        for row,counts in zip(rows,zip(*columns)):
            if tuple(row["key"]) in pruned:
                continue
            category,constant = classify(counts)
            classes[category] += 1
            writer.writerow((",".join(map(str,row["key"])),",".join(map(str,primes)),
                             ",".join(map(str,counts)),category,
                             "" if constant is None else str(constant).lower()))
        tmp = Path(stream.name)
    tmp.chmod(0o644)
    tmp.replace(TRIAGE)
    print("Classes",dict(classes),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primes",nargs="+",type=int,default=PRIMES)
    parser.add_argument("--workers",type=int,choices=(1,2,3),default=3)
    args = parser.parse_args()
    primes = tuple(args.primes)
    if len(set(primes))!=len(primes) or any(p<13 or p>127 or any(p%q==0 for q in range(2,isqrt(p)+1))
                                            for p in primes):
        parser.error("primes must be distinct primes between 13 and 127")
    rows = open_rows()
    print("Queued",len(rows),"rows",flush=True)
    payload = serialize(rows)
    with TemporaryDirectory(dir=HERE) as name:
        exe = Path(name)/"count"
        subprocess.run(["c++","-O3","-std=c++20",str(HERE/"five_mark_modular.cpp"),"-o",str(exe)],check=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            columns = list(pool.map(lambda p:prime_counts(exe,p,payload,len(rows)),primes))
    write_counts(rows,primes,columns)


if __name__=="__main__":
    main()
