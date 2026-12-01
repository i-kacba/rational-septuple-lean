"""Match the triangle patterns with their respective certificates and append new rows to the skip manifest."""
import csv
import fcntl
import io
from itertools import combinations
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
FIELDS = ('configuration','lemma','lean_file','kind')


def patterns(marks):
    from superpositions import VSET, atom, graph5

    fours, fives = [{frozenset(block) for mark in marks for block in atom(mark)[i]} for i in (0,1)]
    graph = graph5(fives)
    bases = {VSET-{center,*ext} for center,neighbours in enumerate(graph)
             for ext in combinations(neighbours,3)}
    zero = [set(mark[1]) for mark in marks if mark[0]=='Z']
    boards = [(frozenset(pair),frozenset(other),frozenset(ends))
              for mark in marks if mark[0]=='P' for _,spare,ends,matched in (mark,)
              for pair,other in (matched,matched[::-1])]
    for p,q in combinations(VSET,2):
        center = frozenset((p,q))
        edges = {block-center for block in fours if center<=block}
        if len(edges)<3:
            continue
        for triple in combinations(sorted(VSET-center),3):
            if not all(frozenset(e) in edges for e in combinations(triple,2)):
                continue
            leaves = frozenset(triple)
            if any(not center&z for z in zero):
                yield 'ThreeQuarters.no_zero_triangle'
            if leaves in bases:
                yield 'RegularTripleDKMS.no_triangle_dkms_base'
            if any(center==pair and ends<=leaves and (leaves-ends)<=other for pair,other,ends in boards):
                yield 'MatchedTriangle.no_matched_triangle'
            for pair,other,ends in boards:
                if len(center & pair)==len(center & ends)==1 and (pair|ends)-center<=leaves and leaves&other:
                    yield 'MixedTriangle.no_mixed_triangle'


def candidates():
    sys.path.insert(0,str(ROOT/'regconf'))
    from superpositions import ALL_MARKS

    for row in csv.DictReader(open(ROOT/'regconf/five_mark_configs.tsv'),delimiter='\t'):
        if row['census_exclusion'] or row['nominal D']!='0':
            continue
        ids = row['configuration']
        marks = [ALL_MARKS[int(i)] for i in ids.split(',')]
        assert json.loads(row['marks']) == json.loads(json.dumps(marks))
        routes = set(patterns(marks))
        for name in sorted(routes,key=lambda s: (s.startswith('MixedTriangle.'),s)):
            chart = 'lean/Disproof/'+name.split('.')[0]+'.lean'
            if name.startswith('MixedTriangle.'):
                yield (ids,'hybrid: '+name+' + PARI rank [0,0], torsion Z/9 (x=-3,1,3,9)',chart,'hybrid')
            else:
                yield (ids,name,chart,'lean')


def append_rows(rows, path):
    with path.open('a+',newline='') as manifest:
        fcntl.flock(manifest,fcntl.LOCK_EX)
        manifest.seek(0)
        existing = csv.DictReader(manifest,delimiter='\t')
        if existing.fieldnames and tuple(existing.fieldnames)!=FIELDS:
            raise ValueError(f'Unexpected manifest header {existing.fieldnames}')
        seen = {row['configuration'] for row in existing}
        buf = io.StringIO()
        out = csv.writer(buf,delimiter='\t',lineterminator='\n')
        if not existing.fieldnames:
            out.writerow(FIELDS)
        counts = {}
        for key,lemma,source,kind in rows:
            if key in seen:
                continue
            assert (kind=='lean' or (kind=='hybrid' and lemma.startswith('hybrid: '))) and (ROOT/source).is_file()
            out.writerow((key,lemma,source,kind))
            seen.add(key)
            counts[lemma] = counts.get(lemma,0)+1
        data = buf.getvalue().encode()
        if data and os.write(manifest.fileno(),data)!=len(data):
            raise OSError('Incomplete manifest append')
        return counts


if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--append':
        with open(sys.argv[2]) as source:
            print(append_rows(csv.reader(source,delimiter='\t'),ROOT/'regconf/five_mark_pruned.tsv'))
    else:
        csv.writer(sys.stdout,delimiter='\t',lineterminator='\n').writerows(candidates())
