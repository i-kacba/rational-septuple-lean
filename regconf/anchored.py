"""Exact incidence census for regular subsets through one product-minus-one pair."""
from itertools import combinations, permutations, product

from sympy import Matrix, ZZ
from sympy.polys.matrices.normalforms import smith_normal_decomp

LEAVES = range(5)
PAIRS = tuple(combinations(LEAVES, 2))
TRIPLES = tuple(combinations(LEAVES, 3))
PERMS = tuple(permutations(LEAVES))


def subsets_of_size_at_most_two(edges, compatible):
    return [(), *((e,) for e in edges),
            *(pair for pair in combinations(edges, 2) if compatible(*pair))]


def orbit_key(mark, blocks4, blocks5):
    def rename(blocks, perm):
        return tuple(sorted(tuple(sorted(perm[x] for x in block)) for block in blocks))

    return min((-1 if mark < 0 else perm[mark], rename(blocks4, perm), rename(blocks5, perm))
               for perm in PERMS)


def relation(indices, anchor=0):
    return (anchor, *(int(i in indices) for i in LEAVES))


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def negate(vector):
    return tuple(-c for c in vector)


def square_arg(vector):
    return max(vector, negate(vector))


def parametrize(mark, blocks4, blocks5):
    matrix = [*(relation(pair) for pair in blocks4),
              *(relation(triple, 1) for triple in blocks5)]
    if mark >= 0:
        matrix.append(relation((mark,), -1))
    rows = Matrix(matrix) if matrix else Matrix(0, 6, [])
    diag, left, right = smith_normal_decomp(rows.to_DM().convert_to(ZZ))
    diag, left, right = (m.to_Matrix() for m in (diag, left, right))
    assert left * rows * right == diag
    assert abs(right.det()) == 1
    rank = len([x for x in diag.diagonal() if x]) if matrix else 0
    return [tuple(right.row(i)[rank:]) for i in range(6)]


def examine(pattern):
    mark, blocks4, blocks5 = pattern
    anchor, *leaves = parametrize(*pattern)
    if negate(anchor) in leaves:
        return 'zero entry'
    if len(set(leaves)) != len(leaves):
        return 'equal entries'
    actual3 = tuple(i for i in LEAVES if leaves[i] == anchor)
    actual4 = tuple(pair for pair in PAIRS if not any(add(*(leaves[i] for i in pair))))
    actual5 = tuple(triple for triple in TRIPLES if not any(add(anchor, *(leaves[i] for i in triple))))
    if actual3 != (() if mark == -1 else (mark,)) or actual4 != blocks4 or actual5 != blocks5:
        return 'additional forced regular subsets'
    base = {square_arg(anchor)}
    attachment = {square_arg(x) for x in leaves} - base
    cross = {square_arg(add(anchor, leaves[i], leaves[j])) for i, j in PAIRS} - base - attachment
    return len(anchor), len(attachment), len(cross)


def patterns():
    blocks4 = subsets_of_size_at_most_two(PAIRS, lambda x, y: not set(x) & set(y))
    blocks5 = subsets_of_size_at_most_two(TRIPLES, lambda x, y: len(set(x) & set(y)) == 1)
    return set(orbit_key(*row) for row in product(range(-1, 5), blocks4, blocks5))


if __name__ == '__main__':
    same = lambda row: (row[0] >= 0, len(row[1]), len(row[2]), row)
    data = sorted(patterns(), key=same)
    for mark, blocks4, blocks5 in data:
        print(f'{mark + 1} ' + ' '.join(''.join(str(x + 1) for x in p) for p in blocks4) + ' | '
              + ' '.join(''.join(str(x + 1) for x in p) for p in blocks5) + ' | '
              + str(examine((mark, blocks4, blocks5))))
