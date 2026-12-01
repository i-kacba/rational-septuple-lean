"""Recheck and serialize exact square-root witnesses for distinct new tuples."""
from itertools import combinations
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path
import sys


def witness(entries):
    vals = tuple(map(F, entries))
    assert len(set(vals)) == len(vals) and all(vals)
    roots = []
    for a,b in combinations(vals,2):
        q = a*b+1
        root = F(isqrt(q.numerator),isqrt(q.denominator))
        assert root**2 == q
        roots.append(str(root))
    return {'entries':entries, 'roots_lexicographic_pairs':roots}


if __name__ == '__main__':
    out = sys.argv[1]
    bank = set()
    for path in sys.argv[2:]:
        data = json.loads(Path(path).read_text())
        for entries in data['new']+data['septuples']:
            bank.add(tuple(entries))
    result = [witness(v) for v in sorted(bank)]
    Path(out).write_text(json.dumps(result,indent=2)+'\n')
    print('independently verified',len(result),'distinct new tuple witnesses')
