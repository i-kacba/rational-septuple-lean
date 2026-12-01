"""Rational marked sextuples and regular seventh entries, as dyadic Newton centres."""
from exceptional_four_fibres import candidates,catalog,pieces,regular,prod,Q,combinations,Counter,Path,json
from exceptional_marks import GROUPS,ALL_MARKS
from superpositions import permutations_to_seed,pairings
from exceptional_ledger import rat_square_local,val
def main():
    sextuples=sorted({tuple(sorted(x)) for _,x in catalog()});seeds=[];stats=Counter()
    for core in sextuples:
        ends=[i for i in range(6) if not regular([a for j,a in enumerate(core) if j!=i])];heads=[]
        for ext in combinations(ends,3):heads.append(('D',6,ext))
        for ext in combinations(ends,2):
            board=sorted(set(range(6))-set(ext))
            if prod(core[i] for i in board)==1:continue
            for match in pairings(board):
                if not pieces(core,match):heads.append(('P',6,ext,match))
        if not heads:continue
        qs=[z for z in candidates(core) if all(1+x*z and rat_square_local(1+x*z,2) for x in core)]
        for h in heads:
            perm=permutations_to_seed(h)[0]
            v=[str(core[perm.index(i)]) for i in range(1,7)]
            seeds.append([h[0],v,list(map(str,sorted(qs)))]);stats[h[0]]+=len(qs)
    Path('four_dyadic_seeds.json').write_text(json.dumps(seeds));print('cores',len(seeds),'ordinary Q2 candidate centres by head',stats)
if __name__=='__main__':main()
