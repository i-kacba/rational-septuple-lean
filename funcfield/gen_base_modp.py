"""Write a base tuple of rational functions in tau over Q, reduced mod p, in baseext/ext7tw format.
usage: python3 -I gen_base_modp.py p out NAME   (NAME: tri = {x1,x2,x3}, quad = {x1,x2,x3,x4} of klein7.py)"""
import sys
from fractions import Fraction as Fr
p = int(sys.argv[1]); out = sys.argv[2]; name = sys.argv[3]
def m(v): v = Fr(v); return v.numerator * pow(v.denominator, p - 2, p) % p
# entries as (N coeffs low->high, D coeffs low->high), forms of degree e
tri = [([-1, -1], [0, 2]),            # x1 = -(T+1)/(2T)
       ([1, 1], [2, 0]),              # x2 = (T+1)/2
       ([-1, -1], [-4, 4])]           # x3 = -(T+1)/(4(T-1))
x4 = ([49, -94, 49], [-12, 0, 12])    # x4 = (49T^2-94T+49)/(12(T^2-1))
ents = tri + ([x4] if name == 'quad' else [])
lines = [str(p)]
for N, D in ents:
    e = len(N) - 1
    lines.append(f"E {e} " + " ".join(str(m(v)) for v in N) + " " + " ".join(str(m(v)) for v in D))
open(out, 'w').write("\n".join(lines) + "\n")
