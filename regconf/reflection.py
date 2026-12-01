"""Reflection-symmetric incidence counts and algebraic quotients."""
from itertools import combinations, permutations, product

from sympy import Poly, cancel, factor_list, prod, symbols

from quadruple_graphs import PAIR_BITS, r4_rows, r5_rows, rank_forcing_rows

V = tuple(range(7))
ORBITS = ((1, 2), (3, 4), (5, 6))
SYM = tuple((0, *(i for j, sign in zip(perm, signs) for i in ORBITS[j][::sign]))
            for perm in permutations(range(3)) for signs in product((1,-1), repeat=3))
BLOCKS = tuple(b for size in (4, 5) for b in combinations(V, size))


def edge(i, j):
    return PAIR_BITS[tuple(sorted((i, j)))]


def reflection_rows():
    for a, b in ORBITS:
        yield edge(0,a) ^ edge(0,b)
        yield edge(0,a)
    for (a,b),(c,d) in combinations(ORBITS,2):
        yield edge(a,c) ^ edge(b,d)
        yield edge(a,d) ^ edge(b,c)


def canonical(blocks):
    return min(tuple(sorted(tuple(sorted(perm[x] for x in block)) for block in blocks)) for perm in SYM)


def square_bound(blocks):
    rows = [*reflection_rows()]
    for block in blocks:
        rows.extend((r4_rows if len(block)==4 else r5_rows)(block))
    return 21-rank_forcing_rows(rows)


def encode(block):
    return ''.join(str(x) for x in block)


tau,x,y,z=symbols('tau x y z')
PARAMS=(tau,x,y,z)
VARS=(tau,x,(tau-x)/(1+tau*x),y,(tau-y)/(1+tau*y),z,(tau-z)/(1+tau*z))


def regular_numerator(block):
    frac=[VARS[i].as_numer_denom() for i in block]
    n=len(frac)
    den=prod(d for _,d in frac)

    def elementary(k):
        return sum(prod(frac[i][0 if i in chosen else 1] for i in range(n))
                   for chosen in combinations(range(n),k))

    e1=elementary(1)
    if n==4:
        return e1**2 - 4*(den+elementary(2)+elementary(4))*den
    return (e1-elementary(5))**2 - 4*(den+elementary(2)+elementary(4))*den


def key_factor(poly):
    return Poly(poly,*PARAMS).monic().as_expr()


def numerator_factors(expr):
    n=cancel(expr).as_numer_denom()[0]
    return {key_factor(f) for f,_ in factor_list(n,*PARAMS)[1]}


def components():
    guards={key_factor(tau*tau+1)}
    for a in VARS:
        guards.update(numerator_factors(a))
    for a,b in combinations(VARS,2):
        guards.update(numerator_factors(a-b))
        guards.update(numerator_factors(1+a*b))
    for rep in (x,y,z):
        guards.add(key_factor(1+tau*rep))
    return {b: {key_factor(f) for f,_ in factor_list(regular_numerator(b),*PARAMS)[1]}-guards
            for b in BLOCKS}


if __name__=='__main__':
    single=sorted({canonical([block])[0] for block in BLOCKS},key=lambda b:(len(b),b))
    supported=components()
    for block in single:
        print('ONE',encode(block),'C',square_bound([block]),'factors',len(supported[block]))
        for f in sorted(supported[block],key=str):
            same = [subset for subset in BLOCKS if f in supported[subset]]
            print('  factor',tuple(Poly(f,q).degree() for q in PARAMS),'forces',
                  '/'.join(map(encode,same)),'C',square_bound(same), 'poly',f if Poly(f,*PARAMS).total_degree()<=4 else '')
    for sizes in [(4,4),(4,5),(5,5)]:
        pairs=sorted({canonical(pair) for pair in combinations(BLOCKS,2)
                      if tuple(sorted(map(len,pair)))==sizes})
        useful=[pair for pair in pairs if square_bound(pair)<=4]
        print('PAIRS',sizes,'total',len(pairs),'nominal qualifying',len(useful))
        for a,b in useful:
            print(' ', encode(a),encode(b),square_bound((a,b)),bool(supported[a]&supported[b]))


def star_key(center, leaves):
    return min((perm[center], tuple(sorted(perm[i] for i in leaves))) for perm in SYM)


def pairings(board):
    a,b,c,d=board
    yield ((a,b),(c,d))
    yield ((a,c),(b,d))
    yield ((a,d),(b,c))


def piezas_key(spare, fifths, matching):
    return min((perm[spare], tuple(sorted(perm[i] for i in fifths)),
                tuple(sorted(tuple(sorted(perm[i] for i in pair)) for pair in matching)))
               for perm in SYM)


def dkms_marks():
    return sorted({star_key(i, group) for i in V for group in combinations(set(V)-{i},3)})


def piezas_marks():
    return sorted({piezas_key(i, fifths, p) for i in V
                   for fifths in combinations(set(V)-{i},2)
                   for p in pairings(sorted(set(V)-{i,*fifths}))})


def dkms_blocks(i, leaves):
    board=set(V)-{i,*leaves}
    return [tuple(sorted(board | set(pair))) for pair in combinations(leaves,2)]


def piezas_blocks(i, fifths, p):
    board=set(V)-{i,*fifths}
    base=[tuple(sorted(board | {leaf})) for leaf in fifths]
    return base, [tuple(sorted(set(fifths) | set(pair))) for pair in p]
