"""Reconcile corrected triple ordering with the running pilot's original inputs."""
import json
from pathlib import Path
import random

OLD = Path('triples500.txt')
NEW = Path('triples500_fixed.txt')


def write_ids(path, ids):
    Path(path).write_text(''.join(f'{i}\n' for i in sorted(ids)))


def prepare():
    old, new = OLD.read_text().splitlines(), NEW.read_text().splitlines()
    mapping, extra = [], []
    for ni, t in enumerate(new):
        if len(mapping) < len(old) and old[len(mapping)] == t:
            mapping.append(ni)
        else:
            extra.append(ni)
    assert len(mapping) == len(old)
    reverse = {ni: oi for oi, ni in enumerate(mapping)}
    n = len(new)
    r = random.Random(20261202)
    new_random_count = len(set(r.sample(range(n), n//100)) & set(extra))
    random1 = set(mapping[i] for i in random.Random(20261201).sample(range(len(old)),len(old)//100))
    needed = n//100 - new_random_count
    if len(random1) > needed:
        random1 = set(r.sample(sorted(random1),needed))
    if len(random1) < needed:
        random1.update(r.sample([i for i in mapping if i not in random1], needed-len(random1)))
    random1.update(r.sample(extra, new_random_count))
    first10 = set(range(n//10))
    assert len(first10) == n//10 and len(random1) == n//100
    for label, sample, previous in [
        ('random1', random1, set(random.Random(20261201).sample(range(len(old)), len(old)//100))),
        ('first10', first10,set(range(len(old)//10))),
    ]:
        reused = {i: reverse[i] for i in sample if i in reverse and reverse[i] in previous}
        additions = sample - reused.keys()
        write_ids(label+'.ids', sample)
        write_ids(label+'.extra.ids', additions)
        print(label, len(sample), len(reused),'reused',len(additions),'new')
        Path(label+'.idmap.json').write_text(json.dumps({old:new for new,old in reused.items()}))


def merge(label, prior, extra, *retries):
    mapping = json.loads(Path(label+'.idmap.json').read_text())
    rows = {}
    for orig in map(json.loads, open(prior)):
        n = mapping.get(str(orig[0]))
        if n is not None:
            orig[0] = n
            rows[n] = orig
    for row in map(json.loads, open(extra)):
        rows[row[0]] = row
    for retry in retries:
        for row in map(json.loads, open(retry)):
            previous = rows[row[0]]
            row[1] += previous[1]
            row[2] += previous[2]
            status = row[3]
            if isinstance(status, list) and (status[3] or not isinstance(previous[3],list) or status[2] >= previous[3][2]):
                rows[row[0]] = row
            else:
                previous[1], previous[2] = row[1], row[2]
    selected = list(map(int, open(label+'.ids')))
    missing = [i for i in selected if i not in rows]
    incomplete = [i for i in selected if i in rows
                  and (not isinstance(rows[i][3],list) or not rows[i][3][3])]
    write_ids(label+'.retry.ids', incomplete)
    with open(label+'.fixed.jsonl','w') as f:
        for i in selected:
            if i in rows:
                print(json.dumps(rows[i]),file=f)
    print(label, 'completed', len(rows),'missing',len(missing),'incomplete',len(incomplete))


if __name__ == '__main__':
    import sys
    prepare() if len(sys.argv) == 1 else merge(*sys.argv[1:])
