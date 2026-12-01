"""Regular-quadruple incidence and formal square-class bounds on seven labels."""
from collections import Counter
from itertools import combinations, permutations

from quintuple_graphs import graph, simple_paths

V = tuple(range(7))
PAIRS = tuple(combinations(V, 2))
QUADS = tuple(combinations(V, 4))
BITS = {quad: 1 << j for j, quad in enumerate(QUADS)}
PAIR_BITS = {pair: 1 << j for j, pair in enumerate(PAIRS)}


def deletion_bound(blocks):
    forced_products = set()
    for deleted in V:
        kept = set(V) - {deleted}
        omit = [tuple(kept - set(quad)) for quad in blocks if deleted not in quad]
        if len(omit) > 4:
            return False
        adj = graph(omit)
        for v in kept:
            if len(adj[v]) > 3:
                return False
            if len(adj[v]) == 3:
                forced_products.add(tuple(sorted(kept - adj[v] - {v})))
            if any(len(path) >= 3 and path[-1] in adj[v] for path in simple_paths(adj, v, (v,))):
                return False
        if len(forced_products) > 1:
            return False
    return True


def fast_exclusions(blocks):
    for pair in PAIRS:
        pair_set = set(pair)
        links = [tuple(set(quad) - pair_set) for quad in blocks if pair_set <= set(quad)]
        adj = graph(links)
        for v in set(V) - pair_set:
            for path in simple_paths(adj, v, (v,)):
                if path[-1] not in adj[v]:
                    continue
                if len(path) in (4, 5):
                    return False
                if len(path) == 3:
                    triangle = set(path)
                    if sum(triangle <= set(block) for block in blocks) > 1:
                        return False
    return True


def rank_forcing_rows(rows):
    pivots = {}
    for row in rows:
        while row:
            high = row.bit_length()
            if high not in pivots:
                pivots[high] = row
                break
            row ^= pivots[high]
    return len(pivots)


def r4_rows(quad):
    a, b, c, d = quad
    yield PAIR_BITS[a, b] ^ PAIR_BITS[c, d]
    yield PAIR_BITS[a, c] ^ PAIR_BITS[b, d]
    yield PAIR_BITS[a, d] ^ PAIR_BITS[b, c]
    yield PAIR_BITS[a, b] ^ PAIR_BITS[a, c] ^ PAIR_BITS[b, c]


def r5_rows(quin):
    for pair in combinations(quin, 2):
        triangle = tuple(a for a in quin if a not in pair)
        yield PAIR_BITS[pair] ^ sum(PAIR_BITS[p] for p in combinations(triangle, 2))
    for quad in combinations(quin, 4):
        yield sum(PAIR_BITS[p] for p in combinations(quad, 2))


def blocks_from_mask(mask):
    return [quad for j, quad in enumerate(QUADS) if mask >> j & 1]


def census():
    rows = [tuple(BITS[tuple(sorted(perm[i] for i in quad))] for quad in QUADS)
            for perm in permutations(V)]
    previous = {0}
    yield previous
    for k in range(1, 7):
        staff = set()
        seen = set()
        for parent in sorted(previous):
            for bit in BITS.values():
                candidate = parent | bit
                if candidate == parent or candidate in seen:
                    continue
                used = [j for j in range(len(QUADS)) if candidate >> j & 1]
                equiv = {sum(row[j] for j in used) for row in rows}
                seen.update(equiv)
                if deletion_bound(blocks_from_mask(candidate)):
                    staff.add(min(equiv))
        previous = staff
        yield staff


if __name__ == '__main__':
    for k, state in enumerate(census()):
        admissible = [blocks for mask in sorted(state) for blocks in [blocks_from_mask(mask)]
                      if fast_exclusions(blocks)]
        missing = Counter(21-rank_forcing_rows(row for quad in blocks for row in r4_rows(quad))
                          for blocks in admissible)
        print(k, len(state), len(admissible), sorted(missing.items()), flush=True)
    print('R5 rank', rank_forcing_rows(r5_rows((0, 1, 2, 3, 4))))
    dkms = [(0, 1, 2, *p) for p in combinations(range(3, 6), 2)]
    print('DKMS inferred rank', rank_forcing_rows(row for quin in dkms for row in r5_rows(quin)))
    piezas = [(0, 1, 2, 3, i) for i in (4, 5)]
    pq = [(0, 1, 4, 5), (2, 3, 4, 5)]
    print('Piezas inferred rank', rank_forcing_rows([
        *(row for quin in piezas for row in r5_rows(quin)),
        *(row for quad in pq for row in r4_rows(quad))]))
