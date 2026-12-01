"""Check torsion and Piezas incidences in the published Rathbun corpus with exact arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scout_formulas import R4, R5, check


def order3(x, y, z):
    m = x*y*z
    a, b = x*y+x*z+y*z, m*(x+y+z)
    f = 1+a+b+m*m
    return f != 0 and (3+2*a+b)**2 == 4*(3+a)*f


def pairing(x):
    a, b, c, d = x
    yield a, b, c, d
    yield a, c, b, d
    yield a, d, b, c


def piezas(q):
    return any((a*b*c*d-1)**2 == 4*(1+a*b)*(1+c*d) for a,b,c,d in pairing(q))


def main():
    source = Path(__file__).resolve().parents[1] / 'lit' / 'rathbun_2001_sextuples.txt'
    counter = Counter()
    for line in source.read_text().splitlines():
        row = re.match(r'^\((\d+)\)\s+\[([^\]]+)\]', line)
        if not row:
            continue
        number, tuple_text = row.groups()
        xs = tuple(Q(x) for x in tuple_text.split(','))
        assert len(xs) == len(set(xs)) == 6 and 0 not in xs and not check(xs), number
        s3 = {t for t in combinations(xs, 3) if order3(*t)}
        dark = any(1 + x*y == 0 for x,y in combinations(xs, 2))
        wedge = []
        p_all = []
        for board in combinations(xs, 4):
            if not piezas(board):
                continue
            p_all.append(board)
            if all(R5(*board, extra) == 0 for extra in xs if extra not in board):
                wedge.append(board)
        both = any(set(t) <= set(q) and all(R5(*(t+pair)) == 0
                                           for pair in combinations(set(xs)-set(t), 2))
                   for t in s3 for q in wedge)
        counter['rows'] += 1
        counter['has_order_3'] += bool(s3)
        counter['has_multiple_order_3'] += len(s3) >= 2
        counter['has_operative_Piezas'] += bool(wedge)
        counter['has_Piezas_equation'] += bool(p_all)
        counter['has_multiple_operative_Piezas'] += len(wedge) >= 2
        counter['has_both_equations'] += bool(s3 and p_all)
        counter['has_both_types'] += bool(s3 and wedge)
        counter['has_both_same_orbit'] += both
        counter['has_zero_pair'] += dark
        counter['has_four_R4'] += sum(R4(*q) == 0 for q in combinations(xs,4)) == 4
        if s3 and wedge:
            print('both mechanism equations in row', number, 'same orbit', both)
    print(dict(counter))


if __name__ == '__main__':
    main()
