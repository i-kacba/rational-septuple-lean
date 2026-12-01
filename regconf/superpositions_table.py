"""Combine the incidence, local and explicit closure ledgers."""
import csv
import json
from collections import Counter,defaultdict

from superpositions import IDS, canonical


def recurse(x):
    return tuple(map(recurse,x)) if isinstance(x,list) else x


def main():
    root=json.load(open('superpositions.json'))
    weak=json.load(open('superpositions_weak.json'))
    modular=json.load(open('superpositions_modular.json'))
    found={tuple(e[0]):e for e in weak}
    finite=defaultdict(set)
    for p,key,row,vals in modular:finite[tuple(key)].add(p)
    literature=[(('P',0,(1,5),((2,6),(3,4))),('P',1,(0,6),((2,4),(3,5)))),
                (('P',0,(5,6),((1,3),(2,4))),('4',(0,1,2,5)),('4',(0,3,4,6)))]
    h27,h25=map(canonical,literature)
    strict=(0,576,597)
    h27_first,h27_second=(0,49,595),(0,49,600)
    more_h27={562:'22',563:'19',568:'14 and 19',598:'14, 17 and 24'}
    shared_pair={562:'19',567:'14',596:'11 and 14',598:'14 and 23'}
    h27_curves={h27_first,h27_second,*((0,49,k) for k in more_h27)}
    shared_curves={(0,48,k) for k in shared_pair}
    everywhere=set(found)|{h25,h27}|h27_curves|shared_curves
    for key in h27_curves|shared_curves|{strict}:
        finite[key].update((5,7,11,13,17,19,23,29,31,37,41))
    selected={
        (0,596,602):('Chart I','Invariant genus 8 and full rooted fixed fibre genus 39',
                    'No ordinary point for height(u)<=100000000 or in the rank-three box [-250,250]^3'),
        (0,565,597):('Chart II','Invariant genus 7, core-root fibre genus 43 and full genus 117',
                    'No ordinary point for height(u)<=2000 on the retained factor'),
        h27:('rStation 84 and 86, H27','Genus 43 on the published rooted fibration',
             'No ordinary point known on this chart'),
        h25:('rStation 86, H25','Invariant genus 7 and full rooted fixed fibre genus 57',
             'Two boundary decodes for height(u)<=2000 on the retained factor'),
        h27_first:('All-place smooth lifts at rational plane boundary points',
                   'Two explicit fully rooted curves of genus 19 and 20',
                   'Only boundary points at height(t)<=1000'),
        h27_second:('All-place smooth lifts at a rational plane boundary point',
                    'Explicit fully rooted curve of genus 26',
                    'Only boundary points at height(t)<=1000'),
        strict:('Exact local weak points with transverse x; see superpositions_strict_local.py',
                'Invariant genus 9 and full rooted fixed fibre genus 57',
                'No ordinary decode at height(u)<=2000 or in the reported rank-one box'),
    }
    selected.update({(0,49,k):('Smooth rational boundary places on the full model',
                              f'Full geometric genus {g}',
                              'No ordinary decode at height(t)<=1000')
                     for k,g in more_h27.items()})
    selected.update({(0,48,k):('Smooth rational boundary places on the full model',
                              f'Full geometric genus {g}',
                              'No ordinary decode at height(r)<=1000')
                     for k,g in shared_pair.items()})
    total=Counter()
    with open('superpositions_table.tsv','w',newline='') as out:
        writer=csv.writer(out,dialect='excel-tab')
        writer.writerow(['IDs','marks','nominal_D','C_seed','C_inc','R','Q2','Q3',
                         'odd primes with smooth points','local evidence','genus','rational points'])
        for row,info in root:
            row=recurse(row); k=tuple(IDS[m] for m in row)
            dimension,C,C0=info[:3]
            is_local=k in everywhere
            local_status='yes' if is_local or k==strict else 'undetermined'
            where,genus,rational=selected.get(k,('','not computed','not searched'))
            if k in found: where+=(' / ' if where else '')+'exact rational weak seed '+str(found[k][3])
            writer.writerow([','.join(map(str,k)),repr(row),dimension,C,C0,*[local_status]*3,
                             ','.join(map(str,sorted(finite[k]))),where,genus,rational])
            total[dimension,C,C0,is_local,bool(finite[k])]+=1
    print('Rows',len(root),'odd-local',sum(bool(values) for values in finite.values()),
          'all places',len(everywhere))
    print('joint distribution',dict(total))


if __name__=='__main__':
    main()
