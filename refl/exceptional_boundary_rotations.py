"""Genus-two product quotient of the full rotating sextuple through its zero centre."""
from pathlib import Path
import json,sys
from collections import Counter
from mw_search import Q,p,sq,certify
def main(H):
    sections={tuple(sorted(map(Q,o['S']))) for o in json.loads(Path('../boundary_seeds.json').read_text())};u=p('x');stats=Counter();hits=[];special=Counter()
    for vs in sorted(sections):
        q=1
        for a in vs:q*=int(a.denominator)*(int(a.denominator)+int(a.numerator)*u)
        abscissae={Q(str(row[0])) for row in p.hyperellratpoints(q,H)};stats['fibres']+=1;stats['quotient abscissae']+=len(abscissae)
        for s in abscissae:
            if not sq(1+s*s) or any(1+s*a==0 or not sq(1+s*a) for a in vs):continue
            stats['strong six spoke lifts']+=1
            if not s or s in vs:special['zero' if not s else 'existing strong']+=1;continue
            out=[-s,*((a-s)/(1+s*a) for a in vs)];assert not certify(out);hits.append(list(map(str,out)))
    print('height',H,'counts',stats,special,'septuples',hits)
if __name__=='__main__':main(int(sys.argv[1]))
