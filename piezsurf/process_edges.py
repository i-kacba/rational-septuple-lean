"""Post-process first-stage edges (1+ab, 1-ab squares):
 * RegularSeven: exact C3 (1-d^2) and the four C4 sign variants (1 -+ c1 d, 1 -+ c2 d) per edge,
   near misses and full solutions (guards + 21-pair check).
 * SignedSeven: triangles in the edge graph (vertices |a|, i.e. u in (0,1)), J for all sign variants.
Usage: process_edges.py edges_file [edges_file ...]
"""
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from regseven_ref import cosin, is_sq, J, signed_seven_check
from verify_nm import exact_mask, classify, variants, NAMES
from regseven_ref import regular_seven_check

edges = set()
for fn in sys.argv[1:]:
    for line in open(fn):
        t = tuple(map(int, line.split()))
        if len(t) == 4:
            edges.add(t)
edges = sorted(edges, key=lambda t: max(t[1], t[3]))
print('edges', len(edges))
near = full = 0
adj = defaultdict(set)
for t in edges:
    p, q, r, s = t
    m, (a, b, al, be) = exact_mask(*t)
    assert m[0] and m[1], t
    nr, fl = classify(m)
    print('EDGE u=%d/%d v=%d/%d height %d  a=%s b=%s ab=%s  mask %s' % (p, q, r, s, max(q, s), a, b, a * b,
          ''.join('1' if x else '0' for x in m)))
    if nr:
        near += 1
        print('   NEAR MISS (3 of 4):', [NAMES[i] for i in range(7) if m[i]])
    for i in fl:
        full += 1
        A, B, AL, BE = variants(a, b, al, be, i)
        Q, outs = regular_seven_check(A, B, AL, BE)
        for ep, T, guards, sept in outs:
            print('   FULL RegularSeven variant', NAMES[i], 'guards', guards, 'SEPTUPLE' if sept else 'not septuple',
                  [str(x) for x in T] if T else None)
    u, v = F(p, q), F(r, s)
    adj[u].add(v); adj[v].add(u)
print('near misses among edges', near, 'full', full)
deg = sorted(((len(n), u) for u, n in adj.items()), reverse=True)
print('vertices', len(adj), 'max degree', deg[0][0] if deg else 0,
      'vertices of degree>=2:', [(str(u), d) for d, u in deg if d >= 2])
def is_edge(v, w):
    a = cosin(v)[0]; b = cosin(w)[0]
    return is_sq(1 + a * b) and is_sq(1 - a * b)


tri = 0
pairs_tested = 0
for u in list(adj):
    for v, w in combinations(sorted(adj[u]), 2):
        # the (v,w) edge may lie outside both searches (both heights large): test it exactly
        if w not in adj[v]:
            pairs_tested += 1
            if is_edge(v, w):
                adj[v].add(w); adj[w].add(v)
                print('NEW EDGE from neighbourhood of', u, ':', v, w)
for u in adj:
    for v, w in combinations(sorted(adj[u]), 2):
        if u < v and w in adj[v]:
            tri += 1
            a, b, c = (cosin(x)[0] for x in (u, v, w))
            for sa, sb, sc in ((1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)):
                A, B, C = sa * a, sb * b, sc * c
                jsq = is_sq(J(A, B, C))
                print('TRIANGLE', u, v, w, 'signs', (sa, sb, sc), 'J square' if jsq else 'J not square')
                if jsq:
                    for P, T, g, sept in signed_seven_check(A, B, C):
                        print('   SignedSeven guards', g, 'SEPTUPLE' if sept else 'not septuple',
                              [str(x) for x in T] if T else None)
print('neighbour pairs tested exactly', pairs_tested, 'triangles', tri)
