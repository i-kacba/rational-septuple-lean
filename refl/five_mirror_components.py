"""Transfer the six five-mark systems and identify their rational places at infinity."""
import csv
import json
import sys
from itertools import combinations, product
from pathlib import Path

from flint import fmpz_mpoly, fmpz_mpoly_ctx

REG = Path(__file__).resolve().parents[1] / 'regconf'
DIS = REG.parent / 'disproof'
sys.path.insert(0, str(REG))
from five_mark_solve import ALL_MARKS, reflected
from exceptional_infinity import graph, F
from exceptional_jets import seeds


def read(path):
    return json.loads(path.read_text())


def rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def plane_factors(key):
    cache = DIS / '.mirror-cache'
    if key[0] == 560:
        name = ','.join(map(str, key))
        ctx = fmpz_mpoly_ctx.get(('u', 'y'))
        return [fmpz_mpoly(s.replace('**', '^'), ctx) for s, _ in read(cache / (name + '.json'))]
    name = '_'.join(map(str, key))
    data = read(REG / ('mirror_' + name + '.json'))
    ctx = fmpz_mpoly_ctx.get(tuple(data['projection']))
    L, x = ctx.gens()
    compact = read(DIS / 'mirror_compact_planes.json')[name]
    get = lambda tag: fmpz_mpoly(compact[tag], ctx)
    if key[-1] == 613:
        low = [get('20x32_0'), get('20x32_1')]
        A, B = [fmpz_mpoly(s, ctx) for s in read(cache / ('norm_' + name + '.json'))]
        norm = A*A + 2*B*B
        assert norm in low
        return [L+x*x-2*x, next(f for f in low if f != norm), norm, get('24x40_0')]
    low = [fmpz_mpoly(s, ctx) for s, _ in read(cache / ('candidate_' + name + '.json'))]
    return [L+x*x-2*x, *low[:3], get('24x46_0'), get('32x62_0')]


def equations_at_infinity(key, large):
    ctx = fmpz_mpoly_ctx.get(('s', 'a', 'b', 'c'))
    s, *v = ctx.gens()
    one = ctx.constant(1)
    coords = [(one, s)]
    for pair, z in zip(F[2], v):
        hi, lo = (1-2*s**3*z, s+2*s*s*z), (2*s*s*z, one)
        coords.extend(hi if i in large else lo for i in pair)
    forms = []
    for index in key:
        e = [one]
        for i in ALL_MARKS[index][1]:
            n, d = coords[i]
            e = [d*a+n*b for a,b in zip(e+[0], [0]+e)]
        odd = e[1] if len(e)==5 else e[1]-e[5]
        forms.append((odd**2-4*e[0]*(e[0]+e[2]+e[4])) // (4*s**4))
        assert forms[-1]*(4*s**4) == odd**2-4*e[0]*(e[0]+e[2]+e[4])
    return forms


def branch(key, large, edges, vertex, forms, factors, p=101, depth=100):
    # For a smooth Q[[s]] branch, an element zero as a series evaluates to
    # zero at s=p. A nonzero residue at s=p certifies nonidentity of series.
    z = list(vertex[1:])
    for f,(i,j) in zip(forms,edges):
        a = f.context().gens()
        a = (0,*a[1:])
        assert f.subs({'s':0}) == (a[j]-a[i])**2-1
    m = p
    for digit in range(1, depth):
        corrections = {0:0}
        differences = []
        for f,(i,j) in zip(forms,edges):
            value = int(f(p,*z))
            assert value % m == 0
            differences.append((-value//m)*pow(2*(vertex[j]-vertex[i]),-1,p) % p)
        for _ in range(3):
            for (i,j),diff in zip(edges,differences):
                if i in corrections: corrections[j]=(corrections[i]+diff)%p
                elif j in corrections: corrections[i]=(corrections[j]-diff)%p
        z = [v + m*corrections[i] for i,v in enumerate(z,1)]
        m *= p
        if digit < 5 or digit % 5: continue
        L = p*p*pow(1+p*p,-1,m)%m
        U = [1]
        for pair,v in zip(F[2],z):
            small = L*(1+2*p*v)%m
            big = pow(1+2*p*v,-1,m)
            U.extend(big if i in large else small for i in pair)
        if len(set(U)) != 7 or L in U: continue
        # z_i=U_i-L; actual x_i=z_i/(L*t), t=1/s. The seven
        # distinct U_i separate the labelled entries, including the axis.
        if key[0]==560:
            X,Y = U[1],(U[2]+U[3]+U[1]-1)*pow(2,-1,m)%m
            assert (Y*Y-U[3])%m==0
        else:
            X,Y = L,U[1 if key[-1]==613 else 3]
        candidates = [i for i,f in enumerate(factors,1) if int(f(X,Y))%m==0]
        assert candidates
        if len(candidates)==1:
            return candidates[0], dict(large=large, offsets=vertex, prime=p, precision=digit+1)


def main():
    roster = rows(REG / 'five_mark_posdim.tsv')
    assert len(roster)==6
    output = {}
    for item in roster:
        key = tuple(map(int,item['configuration'].split(',')))
        triple = tuple(map(int,item['inherited_row'].split(',')))
        extra, = set(key)-{455,*triple}
        normalized = {}
        for i in key[1:]:
            f = reflected(ALL_MARKS[i][1])
            normalized[i] = f/f.leading_coefficient()
        match, = [i for i in triple if normalized[i]==normalized[extra]]
        assert len(set(map(str,normalized.values())))==3
        fs = plane_factors(triple)
        comp = [c for c in rows(DIS/'mirror_components.tsv') if c['row']==item['inherited_row']]
        assert [tuple(map(int,c['bidegree'].split('×'))) for c in comp]==[f.degrees() for f in fs]
        seen = {}
        for large in product(*F[2]):
            edges = graph(triple, large)
            if not edges or len(set(edges))!=3: continue
            forms = equations_at_infinity(triple,large)
            for v in seeds(edges):
                found = branch(triple,large,edges,v,forms,fs)
                if found: seen.setdefault(found[0],found[1])
        archived = [
            {**{k:c[k] for k in ('component','bidegree','multiplicity','genus','physical_genus','strong_genus')},
             'archived_status':c['status']}
            for c in comp
        ]
        ans=dict(triple=triple,duplicate=[match,extra],all_place_witnesses=seen,components=archived)
        output[item['configuration']]=ans
        print(key,match,extra,'local branches',seen,flush=True)
    Path('five_mirror_branches.json').write_text(json.dumps(output,indent=2)+'\n')


if __name__=='__main__':
    main()
