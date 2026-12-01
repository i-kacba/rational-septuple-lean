"""Exact verification of (p,q,r,s) candidates: which of C1,C2,C3,V1..V4 are squares.
Prints near misses (>=3 of the 4 RegularSeven conditions for some sign variant) and full solutions,
and runs the RegularSeven guard check / 21-pair verification on full solutions."""
import sys
from fractions import Fraction as F
from regseven_ref import cosin, is_sq, regular_quantities, regular_seven_check

NAMES = ['1+ab', '1-ab', '1-d^2', '1-c1d', '1+c1d', '1-c2d', '1+c2d']


def exact_mask(p, q, r, s):
    a, al = cosin(F(p, q)); b, be = cosin(F(r, s))
    Q = regular_quantities(a, b, al, be)
    c1, d = Q['c'], Q['d']
    c2 = (a - b) / (1 - a * b)
    vals = [Q['q1'], Q['q2'], Q['q3'], 1 - c1 * d, 1 + c1 * d, 1 - c2 * d, 1 + c2 * d]
    return [is_sq(x) for x in vals], (a, b, al, be)


def classify(mask):
    c = mask[0] + mask[1] + mask[2]
    full = [i for i in range(3, 7) if mask[i] and c == 3]
    near = (c == 3) or (c >= 2 and any(mask[3:]))
    return near, full


def variants(a, b, al, be, i):
    """sign variant (a,b,alpha,beta) realising V_i as 1 - c d with the theorem's c,d"""
    if i == 3: return a, b, al, be          # 1 - c1 d
    if i == 4: return a, b, -al, be         # 1 + c1 d  -> flip alpha (d -> -d)
    if i == 5: return a, -b, al, be         # 1 - c2 d  (b -> -b)
    if i == 6: return a, -b, -al, be


if __name__ == '__main__':
    seen = 0
    for line in open(sys.argv[1]):
        t = list(map(int, line.split()[:4]))
        if len(t) < 4:
            continue
        seen += 1
        mask, (a, b, al, be) = exact_mask(*t)
        near, full = classify(mask)
        if near:
            print('NEAR' if not full else 'FULL', t, ''.join('1' if m else '0' for m in mask),
                  [NAMES[i] for i in range(7) if not mask[i]][:3])
        for i in full:
            A, B, AL, BE = variants(a, b, al, be, i)
            Q, outs = regular_seven_check(A, B, AL, BE)
            for ep, T, guards, sept in outs:
                print('  RegularSeven variant', NAMES[i], 'e=', ep, 'guards', guards, 'septuple', sept,
                      [str(x) for x in T] if T else None)
    print('checked', seen)
