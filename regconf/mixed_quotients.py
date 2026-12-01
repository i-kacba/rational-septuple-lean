"""Search the genus-2 quotient of fixed-product same-orbit DKMS–Piezas curves."""
import argparse
from collections import Counter
from fractions import Fraction as F

from cypari2 import Pari

from mixed_search import check, positive_heights, regular_fifths, sqrtq


def search(rbound, wbound):
    pari = Pari()
    v = pari('x')
    stats = Counter()
    for r0 in positive_heights(rbound):
        for r in (r0,-r0):
            if r in (F(-1), F(1,2), F(1)):
                continue
            stats['fibres'] += 1
            n,d = r.numerator,r.denominator
            aa = v*v-4
            bb = (d*v-2*n)*(d**3*v-8*n**3+6*n*d*d)
            cc = d**4*v*v + (-8*n*n*d*d+4*n*d**3)*v + 16*n**4+16*n**3*d-28*n*n*d*d
            quotient = aa*bb*cc
            if r == F(-1,2):
                quotient = (v+1)*(v+2)*(v*v-4*v-8)
            for w in {F(str(point[0])) for point in pari.hyperellratpoints(quotient,wbound)}:
                if abs(w) <= 2:
                    continue
                stats['real_quotient_points'] += 1
                ms = sqrtq(w*w-4)
                if not ms:
                    continue
                m=ms/2
                ab=r*r-1
                c=m/ab
                v0=(m*m+3*ab+2-r**3*w)/(ab*m)
                diff=sqrtq(v0*v0-4*ab)
                if not diff:
                    continue
                a,b=(v0+diff)/2,(v0-diff)/2
                d0=(2*r-1)/(c*(r-1)**2)
                total=(a,b,c,d0)
                if len(set(total)) != 4 or 0 in total or check(total) or m*d0 == 1:
                    continue
                stats['rooted_boards'] += 1
                e,f=regular_fifths(*total)
                all_entries=(*total,e,f)
                if len(set(all_entries)) == 6 and 0 not in all_entries and not check(all_entries):
                    stats['full_sextuples'] += 1
                    print('MIXED SEXTUPLE', r,w,all_entries,flush=True)
                elif e*f==0:
                    stats['zero_fifth'] += 1
    print(dict(stats),flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rbound',type=int)
    parser.add_argument('wbound',type=int)
    args=parser.parse_args()
    search(args.rbound,args.wbound)
