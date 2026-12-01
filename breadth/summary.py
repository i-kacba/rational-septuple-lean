"""Summarize a breadth pilot against the fixed sextuple corpus."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import statistics
import sys


def canon(xs):
    xs = tuple(sorted(map(F, xs)))
    return min(xs, tuple(-x for x in xs[::-1]))


if __name__ == '__main__':
    rows = {canon(xs): tags for xs, tags in map(json.loads, open('sextuples.jsonl'))}
    baseline = {xs for xs, tags in rows.items() if 'Rathbun' in tags or 'Paper 9' in tags}
    for path in sys.argv[1:]:
        data = list(map(json.loads, open(path)))
        rank = Counter(tuple(r[3]) if isinstance(r[3],list) else r[3] for r in data)
        sixes = {canon(xs) for r in data for xs in r[6]}
        sevens = {canon(xs) for r in data for xs in r[7]}
        near = {canon(xs) for r in data for xs, _ in r[8]}
        cpu = statistics.mean(r[1] for r in data)
        print(path, 'rows', len(data), 'cpu', round(sum(r[1] for r in data), 3),
              's/triple mean', round(cpu, 6), 'median', round(statistics.median(r[1] for r in data), 6),
              'projected core-hours', *(round(cpu*n/3600,2) for n in (873067,1903513)))
        print('rank and saturation', rank)
        print('lattice points', sum(r[4] for r in data), 'extensions', sum(r[5] for r in data))
        print('sextuples',len(sixes),'known baseline',len(sixes&baseline), 'new baseline',len(sixes-baseline),
              'known broader',len(sixes&rows.keys()),'new broader',len(sixes-rows.keys()),
              'septuples',len(sevens),'near',len(near))
        def serialize(xs):
            return [str(x) for x in xs]
        out = {kind: [serialize(xs) for xs in sorted(values)]
               for kind,values in [('known', sixes&rows.keys()), ('new', sixes-rows.keys()),
                                   ('septuples',sevens),('near',near)]}
        Path(path).with_suffix('.summary.json').write_text(json.dumps(out, indent=2)+'\n')
