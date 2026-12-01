# Verify a candidate tuple with exact Fraction arithmetic: distinct, nonzero, x*y+1 square (0 allowed).
import sys, itertools
from fractions import Fraction as Fr
from math import isqrt
def issq(q):
    if q<0: return False
    return isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
def check(S):
    S=[Fr(s) for s in S]
    assert len(set(S))==len(S) and all(s!=0 for s in S), 'not distinct/nonzero'
    bad=[(x,y) for x,y in itertools.combinations(S,2) if not issq(x*y+1)]
    n=len(S)*(len(S)-1)//2
    print(f'{n-len(bad)}/{n} pairs square', 'FAIL:' if bad else 'OK', bad[:5])
    return not bad
if __name__=='__main__':
    check(sys.argv[1:])
