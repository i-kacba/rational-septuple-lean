"""Necessary marked graph censuses for regular quintuples in a septuple."""
from collections import Counter
from itertools import combinations, permutations, product

V = range(7)
E = tuple(combinations(V, 2))
BITS = {edge: 1 << j for j, edge in enumerate(E)}


def rows_of_perm(perms):
    return [tuple(BITS[tuple(sorted((perm[i], perm[j])))] for i, j in E) for perm in perms]


def orbit(mask, rows):
    used = [j for j in range(len(E)) if mask >> j & 1]
    return {sum(row[j] for j in used) for row in rows}


def graph(edges):
    neighbors = [set() for _ in V]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    return neighbors


def simple_paths(neighbors, src, visited):
    for dest in neighbors[src] - set(visited):
        trail = visited + (dest,)
        yield trail
        yield from simple_paths(neighbors, dest, trail)


def valid(edges, antipodal=False, unit=False, unit2=False):
    if unit:
        return all(i >= 2 for i, j in edges) and len({v for e in edges for v in e}) == 2*len(edges)
    adj = graph(edges)
    for v in V:
        if antipodal and v >= 2:
            if len(adj[v] - {0, 1}) > 1:
                return False
            if len(adj[v]) >= 3 and (not {0, 1} <= adj[v] or unit2):
                return False
        for u in adj[v]:
            if adj[v] & adj[u]:
                return False
    if not antipodal:
        return True
    anchors = {0, 1}
    for v in V:
        for path in simple_paths(adj, v, (v,)):
            if len(path) == 7:
                return False
            if path[-1] in adj[v] and len(path) >= 4:
                if len(path) >= 5 or not anchors <= set(path):
                    return False
    return True


def census(antipodal=False, unit=False, unit2=False):
    if antipodal:
        perms = (head + tail for head, tail in product(permutations(range(2)), permutations(range(2, 7))))
    else:
        perms = permutations(V)
    rows = rows_of_perm(perms)
    previous = {0}
    all_reps = {0}
    while previous:
        visited = set()
        representatives = set()
        for mask in sorted(previous):
            for edge in E:
                candidate = mask | BITS[edge]
                if candidate == mask or candidate in visited:
                    continue
                together = orbit(candidate, rows)
                visited.update(together)
                edges = [e for e in E if candidate & BITS[e]]
                if valid(edges, antipodal, unit, unit2):
                    representatives.add(min(together))
        previous = representatives
        all_reps.update(previous)
    return all_reps


if __name__ == '__main__':
    for name, opts in [('ordinary/unmarked', {}), ('antipodal', {'antipodal': True}),
                       ('antipodal |v2|=1', {'antipodal': True, 'unit2': True}),
                       ('antipodal v2=0', {'antipodal': True, 'unit': True})]:
        out = census(**opts)
        stats = Counter(sum(bool(mask & bit) for bit in BITS.values()) for mask in out)
        print(name, sorted(stats.items()), 'total', len(out), flush=True)
        if name == 'antipodal':
            for mask in sorted(out, key=lambda mask: (mask.bit_count(), mask)):
                print(' ', ' '.join(''.join(map(str, e)) for e in E if mask & BITS[e]))
