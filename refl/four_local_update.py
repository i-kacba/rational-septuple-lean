"""Join verified new place certificates without overwriting another searcher's ledger fields."""
import json
from collections import defaultdict
from pathlib import Path
from four_low_queue import join,restore_result

def read(path):
    path=Path(path)
    return json.loads(path.read_text()) if path.exists() else {}

def conclusions():
    places=defaultdict(set)
    sources={}
    for key in read("four_extra_places.json"):
        sources[key]="rational branch with double zeros, four_extra_places.json"
    for file in Path("four_algebraic_places").glob("*.json"):
        if "Q" in read(file)["fields"]:
            sources[file.stem]="rational signed boundary solution, four_algebraic_places"
    for file in Path("four_tropical_places").glob("*.json"):
        data=read(file)
        if "rational" in data:sources[file.stem]="rational boundary branch, four_tropical_places"
        for p in data.get("local",{}):places[file.stem].add("Q_"+p)
    for key in read("four_last_jets.json"):
        sources[key]="rational Laurent jet on six original equations, four_last_jets.json"
    for key in read("four_real_remaining.json"):places[key].add("R")
    return sources,places

def apply(row,sources,places):
    if row["family"]!="four marks":return
    key=row["key"]
    for field in places.get(key,()):
        if field in row:row[field]="yes"
    if key in sources:
        row["local_status"]="soluble at every place"
        for field in row:
            if field=="R" or field.startswith("Q_"):row[field]="yes"
        row["point"]="boundary place; no ordinary rational point known"
        if sources[key] not in row["source"]:row["source"]+="; "+sources[key]

def main():
    sources,places=conclusions()
    ranking=read("four_rank_search.json")
    def update(rows):
        for row in rows:
            apply(row,sources,places)
            if row.get("claimed_by")=="refl" and row["family"]=="four marks":
                if not restore_result(row) and ranking.get(row["key"],{}).get("search"):
                    row["projection_search"]=ranking[row["key"]]["search"]
        return True
    join(update)
    print("new all-place charts",len(sources))

if __name__=="__main__":main()
