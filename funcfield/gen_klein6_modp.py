"""Write the Klein sextuple (over Q(i), entries in tau) reduced mod p (p = 1 mod 4) in fam7/ext7tw format.
usage: python3 -I gen_klein6_modp.py p out [drop_index]"""
import sys
p = int(sys.argv[1]); out = sys.argv[2]; drop = int(sys.argv[3]) if len(sys.argv) > 3 else -1
i = next(x for x in range(2, p) if x * x % p == p - 1)
inv3 = pow(3, p - 2, p)
E = [([0, 3*i], [1, 0]), ([3*i, 0], [0, 1]), ([2*i*inv3, -i*inv3], [1, 0]), ([-i*inv3, 2*i*inv3], [0, 1]),
     ([(4+3*i)*inv3, (4-3*i)*inv3], [-1, 1]), ([(-4+3*i)*inv3, -(4+3*i)*inv3], [-1, 1])]
lines = [str(p)]
for k, (N, D) in enumerate(E):
    if k == drop: continue
    lines.append("E 1 " + " ".join(str(v % p) for v in N) + " " + " ".join(str(v % p) for v in D))
open(out, 'w').write("\n".join(lines) + "\n")
