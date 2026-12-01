from collections import Counter, defaultdict
from fractions import Fraction as F
from html import unescape
from itertools import combinations, permutations
from pathlib import Path
from math import isqrt
import csv
import json
import re
import sys

from cypari2 import Pari

DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(DIR.parent))
from scout_formulas import ALMOST_SEPTUPLES, P6, R4, R5, SQUARE_DENOM, check, croatian_olive, is_sq, olive_k_points, parse

PARI = Pari()
LABELS = 'abcdefg'


def canonical(values):
    return min(tuple(sorted(values)), tuple(sorted(-x for x in values)))


def source_bank():
    page = (DIR / 'sources/post110.html').read_text()
    bank = {}
    for start, body in re.findall(r'<ol(?: start="(\d+)")?>(.*?)</ol>', page, re.S):
        if start not in ('', '84', '92'):
            continue
        for i, line in enumerate(re.findall(r'<li>(.*?)</li>', body, re.S), int(start or '1')):
            line = unescape(re.sub(r'<[^>]+>', '', line)).replace('−', '-')
            try:
                row = tuple(F(x.strip()) for x in line.split(','))
            except ValueError:
                continue
            if len(row) == 7:
                assert i not in bank, (i, row)
                assert check(row) == [(5, 6)], (i, row)
                bank[i] = row
    assert sorted(bank) == list(range(1,93)), sorted(bank)
    return bank


def patterns(values, miss):
    n = len(values)
    bad = {frozenset(ij) for ij in miss}
    groups = {key: [] for key in ('R3', 'R4', 'R5', 'P6', 'piezas', 'regular_twins', 'torsion', 'S_torsion', 'zero_pairs', 'square_denominators', 'strong', 'strong_pairs')}
    good_quad = []
    for k, polynomial in ((3, lambda a,b,c: (a+b-c)**2-4*(a*b+1)), (4,R4), (5,R5), (6, lambda *xs: P6(xs))):
        key = 'P6' if k == 6 else f'R{k}'
        for idx in combinations(range(n), k):
            support = frozenset(idx)
            if any(b <= support for b in bad):
                continue
            xs = [values[i] for i in idx]
            if polynomial(*xs) == 0 or (k == 3 and any(polynomial(*xs[j:],*xs[:j]) == 0 for j in (1,2))):
                groups[key].append(idx)
            if k == 4:
                good_quad.append(idx)
                a,b,c,d = idx
                for i,j,k1,l in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
                    p,q = values[i]*values[j],values[k1]*values[l]
                    if (p*q-3)**2 == 4*(p+q+3):
                        groups['piezas'].append((i,j,k1,l))
            if k == 3:
                a,b,c = xs
                u,v,w = a*b,a*c,b*c
                E = PARI.ellinit([0, str(u+v+w), 0, str(u*v+u*w+v*w), str(u*v*w)])
                t = tuple(int(x) for x in PARI.elltors(E)[1])
                groups['torsion'].append((idx,t))
                s_sq = (1+u)*(1+v)*(1+w)
                assert is_sq(s_sq)
                s = F(isqrt(s_sq.numerator), isqrt(s_sq.denominator))
                S = PARI([1,str(s)])
                order = 0 if t == (2,2) and s else int(PARI.ellorder(E,S))
                if order:
                    groups['S_torsion'].append((idx,order))
    good_quints = [frozenset(q) for q in groups['R5']]
    for q in good_quad:
        qq = frozenset(q)
        vs = [i for i in range(n) if i not in qq and qq | {i} in good_quints]
        for u,v in combinations(vs,2):
            groups['regular_twins'].append((q, (u,v), frozenset((u,v)) not in bad))
    groups['zero_pairs'] = [ij for ij in combinations(range(n),2) if values[ij[0]]*values[ij[1]] == -1]
    groups['strong'] = [i for i,x in enumerate(values) if is_sq(1+x*x)]
    groups['strong_pairs'] = [ij for ij in combinations(groups['strong'],2) if frozenset(ij) not in bad]
    groups['square_denominators'] = [i for i,x in enumerate(values) if is_sq(x.denominator)]
    return groups


def regular_type(groups, miss):
    blocks = {key: groups[key] for key in ('R3','R4','R5','P6')}
    if len(miss) == 1:
        d,e = miss[0]
        other = set(range(7)) - {d,e}
        orderings = (p+tail for p in permutations(other) for tail in ((d,e),(e,d)))
    else:
        orderings = permutations(range(7))
    def encode(order):
        f = {old:new for new,old in enumerate(order)}
        return tuple(tuple(sorted(sum(1<<f[i] for i in block) for block in bs)) for bs in (miss,*blocks.values()))
    best = min(encode(order) for order in orderings)
    if len(miss)==1:
        best = best[1:]
    return '|'.join(','.join(''.join(LABELS[i] for i in range(7) if m & 1<<i) for m in p) for p in best)


def rathbun():
    rows = {}
    for i, s in re.findall(r'^\((\d+)\)\s+\[([^\]]+)\]', (DIR.parent / 'lit/rathbun_2001_sextuples.txt').read_text(), re.M):
        xs = tuple(F(x.strip()) for x in s.split(','))
        if len(xs) == 6:
            assert len(set(xs)) == 6 and all(xs) and not check(xs), (i,xs)
            rows[int(i)] = xs
    assert len(rows) == 2001, len(rows)
    return rows


def rathbun_joins(rows):
    faces = defaultdict(list)
    for i, s in rows.items():
        for sign in (1,-1):
            xs = frozenset(sign*x for x in s)
            for face in combinations(sorted(xs),4):
                faces[face].append((i,xs))
    out = defaultdict(set)
    cache = {}
    for family in faces.values():
        for (i,s),(j,t) in combinations(family,2):
            u = s | t
            if len(u) not in (7,8):
                continue
            choices = [u] if len(u) == 7 else [u-{x} for x in s ^ t]
            for xs in choices:
                key=canonical(xs)
                if key not in cache:
                    cache[key] = len(check(key))
                if cache[key] <= 2:
                    out[key].add((min(i,j),max(i,j)))
    return out


def main():
    rows = {}
    def add(values, src):
        assert len(values) == len(set(values)) == 7 and all(values), (src,values)
        key = canonical(values)
        if key not in rows:
            rows[key] = (values, [])
        rows[key][1].append(src)
    bank=source_bank()
    for j,s in bank.items():
        add(s, f'rStation post 110 #{j}')
    olive_bank=[]
    for line in (DIR/'sources/olive_bank92.txt').read_text().splitlines():
        if line and not line.startswith('#'):
            j,*fields=line.split()
            xs=tuple(map(F,fields))
            assert xs==bank[int(j)], (j,xs)
            olive_bank.append(canonical(xs))
            add(xs,f'rStation Paper 125 bank #{j}')
    reduced_bank=[]
    for line in csv.DictReader((DIR/'sources/canonical_bank92.csv').open()):
        xs=tuple(map(F,line['entries_sorted'].split()))
        assert check(xs)==[tuple(int(j)-1 for j in line['failing_pair_1based'].strip('()').split(','))]
        reduced_bank.append(canonical(xs))
        add(xs,f'rStation Paper 166 {line["id"]}')
    assert len(set(olive_bank))==len(set(reduced_bank))==92 and set(olive_bank)==set(reduced_bank)
    for row in json.loads((DIR/'sources/p85_bank42.json').read_text()):
        xs=tuple(map(F,row['members']))
        misses=check(xs)
        assert len(misses)==1 and set(xs[i] for i in misses[0])==set(map(F,row['bad_pair']))
        add(xs,f'rStation Paper 85 bank #{row["number"]}')

    for j,s in enumerate(re.findall(r'\{([^{}]*)\}', (DIR.parent / 'lit/skoro4.txt').read_text()),1):
        vals = tuple(F(x.strip()) for x in s.split(',') if x.strip())
        assert len(check(vals)) == 1, (j,vals)
        add(vals, f'Dujella skoro4 #{j}')
    for j,(q,u,v) in enumerate(ALMOST_SEPTUPLES,1):
        add(tuple(parse(q)+[F(u),F(v)]), f'Dujella ratio.html #{j}')
    for n, tors, k in olive_k_points(5):
        try:
            xs = tuple(croatian_olive(k))
        except ZeroDivisionError:
            continue
        if all(xs) and len(set(xs)) == 7:
            add(xs, f'Croatian olive k={k}')
    if (DIR / 'extras.tsv').exists():
        for line in (DIR / 'extras.tsv').read_text().splitlines():
            if line and not line.startswith('#'):
                src,s = line.split('\t')
                add(tuple(F(x) for x in s.split()), src)
    joins = rathbun_joins(rathbun())
    for xs, refs in sorted(joins.items()):
        # Record every independent seven-element join with >=19 conditions.
        add(xs,'Rathbun ' + ','.join(f'{i}+{j}' for i,j in sorted(refs)))
    data = []
    for i,(xs,sources) in enumerate(rows.values(),1):
        bad = check(xs)
        groups = patterns(xs, bad)
        case = {'id':i,'entries':[str(x) for x in xs],'failures':bad,'failed_radicands':[str(1+xs[v]*xs[w]) for v,w in bad], 'sources':sources,'structure':groups,'regular_type':regular_type(groups,bad)}
        data.append(case)
    (DIR / 'census.json').write_text(json.dumps(data,indent=1)+'\n')
    for tag, subset in (('all',data),('20 edges',[r for r in data if len(r['failures'])==1]),('bank',data[:92]),('19 edges',[r for r in data if len(r['failures'])==2])):
        print(tag,len(subset))
        keys = [key for key in subset[0]['structure'] if key not in ('torsion','square_denominators')]
        for k in keys:
            print(k, dict(sorted(Counter(len(r['structure'][k]) for r in subset).items())))
        print('torsion',Counter(tuple(t) for r in subset for _,t in r['structure']['torsion']))
        print('structure types',len(set(r['regular_type'] for r in subset)))
    print('Rathbun',len(joins),Counter(len(check(s)) for s in joins))
    print('sources',Counter(s.split(' #')[0].split(' k=')[0].split(' +')[0].split(' ')[0] for r in data for s in r['sources']))
    for r in data:
        if len(r['failures']) == 0 or any(r['structure'][k] for k in ('S_torsion','piezas','strong_pairs','zero_pairs')):
            print('special',r['id'],r['sources'],r['structure']['S_torsion'],r['structure']['piezas'],r['structure']['strong_pairs'],r['structure']['zero_pairs'])


if __name__ == '__main__':
    main()
