"""Local consistency of nominally qualifying two-block reflection patterns."""
from collections import Counter
from itertools import combinations

from reflection import BLOCKS, ORBITS, canonical, encode, square_bound
from reflection_modular import fint, rank_mod, reg_gradient, regular_block, restricted


def main():
    classes={canonical(pair) for pair in combinations(BLOCKS,2)}
    qualifying={pair for pair in classes if square_bound(pair)<=4}
    found={}
    cycle_sample=None
    for p in (67,79,101,127,151,181,211,251,293):
        for tau in range(1,(p+1)//2):
            for vals in fint(p,tau):
                regs=[b for b in BLOCKS if regular_block(b,vals)%p==0]
                for a,b in combinations(regs,2):
                    pair=canonical([a,b])
                    if pair in qualifying and pair not in found:
                        g=[restricted(p,vals,reg_gradient(block,vals)) for block in (a,b)]
                        if rank_mod(p,g)==2:
                            found[pair]=p,vals,(a,b)
                if cycle_sample is None:
                    for I,J,K in [(ORBITS[i],ORBITS[(i+1)%3],ORBITS[(i+2)%3]) for i in range(3)]:
                        blocks=[tuple(sorted((0,*I,j,k))) for j in J for k in K]
                        if all(block in regs for block in blocks):
                            cycle_sample=(p, vals, blocks)
        if len(found)==len(qualifying) and cycle_sample:
            break
    counts=Counter()
    for pair in sorted(qualifying):
        size=tuple(sorted(map(len,pair)))
        counts[size, pair in found]+=1
        print(*map(encode,pair), 'C', square_bound(pair), found.get(pair))
    print('COUNTS',dict(counts))
    print('CYCLE',cycle_sample)


if __name__=='__main__':
    main()
