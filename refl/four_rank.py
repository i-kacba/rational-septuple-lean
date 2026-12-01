"""Join certified genera, coarse bounds on the remaining quotients, and exact search coverage."""
from four_dyadic_model import *
from four_height import load_rows,tag,EXCLUDED
from itertools import permutations
def read(n):return json.loads(Path(n).read_text())
@lru_cache(None)
def degs(eq):
    return [max(m[i] for m,c in terms(eq)) for i in range(7)]
def fibre_bound(eqs,i):
    cols=[j for j in range(7) if j!=i];s={0:1}
    for eq in eqs:
        nxt={};d=degs(eq)
        for mask,n in s.items():
            for j in cols:
                if mask&(1<<j) or not d[j]:continue
                k=mask|(1<<j);nxt[k]=nxt.get(k,0)+n*d[j]
        s=nxt
    return sum(s.values())
def main():
    lookup=load_rows();places=read('four_boundary_places.json');branch=read('four_branch.json');a=read('four_absolute.json');quot=read('four_quotient.json');out={}
    deep_path=Path('four_decode_1000000.json')
    height=1000000 if deep_path.exists() else 100000
    decode=read(deep_path if deep_path.exists() else 'four_decode.json')
    assert set(lookup)==set(decode['rows']) and len(lookup)==28
    low=read('four_low_lifts.json') if Path('four_low_lifts.json').exists() else {}
    exceptional=read('four_low_exceptions.json') if Path('four_low_exceptions.json').exists() else {}
    other_exclusions=read('four_other_exceptions.json') if Path('four_other_exceptions.json').exists() else {}
    for ky in places:
        k=tuple(map(int,ky.split(',')))
        # Every coordinate at this place has a pole or vanishes non-identically.
        # Hence every two-coordinate image is a curve.
        eq1,eq2=systems(k)
        ds=[min(fibre_bound(eq1,i),fibre_bound(eq2,i)) for i in range(7)]
        assert all(ds)
        upper,ij=min(((ds[i]-1)*(ds[j]-1),(i,j)) for i,j in combinations(range(7),2))
        out[ky]=dict(genus=f'coordinate-image genus <= {upper} (multihomogeneous bound only)',upper=upper,axes=ij,degrees=ds,search='')
    swaps={label:read('four_'+filename+'.json') for label,filename in [('pair-swap quotient','swap'),('diagonal quotient','diagonal')]}
    for ky,info in lookup.items():
        rec=decode['rows'][ky];assert not rec['free']
        choices=[]
        for d,s in info['factors']:
            key=tag(s)
            if key not in branch[ky]:continue
            g=read('four_genera/'+key+'.json');assert g['exact'] and (g['abs_certificate'] or a[key])
            choices.append((g['high'],int(d[1]),key,'plane'))
            if key in quot:
                qg=quot[key]['genus'];assert qg['exact']
                choices.append((qg['high'],int(d[1])//2,key,'reciprocal quotient'))
            for label,other in swaps.items():
                if key in other:
                    q=other[key];assert q['genus']['exact'];choices.append((q['genus']['high'],q['degree'][0],key,label))
        assert choices
        g,deg,key,how=min(choices)
        out[ky].update(genus=f'{g} ({how}, certified dominated image)',g=g,how=how,factor=key,degree_r=deg,search=f"H(r)<={height}; every ordinary chart branch; {sum(t['key']==ky for t in decode['hits'])} septuples",all_quotients=sorted(set(choices)))
        for factor in sorted(set(rec['factors']) & low.keys()):
            result=low[factor]
            out[ky]['search']+=f"; genus-one eliminant {factor}, rank {result['rank_bounds'][0]}, {result['stats']['points']} group points, {len(result['hits'])} ordinary lifts"
            if factor in exceptional.get(ky,{}):
                assert not exceptional[ky][factor]["hits"]
                out[ky]['search']+='; generic guard and all exceptional intersections exclude ordinary septuples on this factor'
        for factor,data in other_exclusions.get(ky,{}).items():
            assert not data['hits']
            out[ky]['search']+=f'; genus-{read("four_genera/"+factor+".json")["high"]} eliminant {factor} excluded at every height'
        if '59882c3d5bd2bf63' in exceptional.get(ky,{}):
            assert not exceptional[ky]['59882c3d5bd2bf63']['hits']
            out[ky]['search']+='; genus-zero eliminant has no ordinary rational lifts at any height'
        if key in quot:
            ext=Path('four_elliptic_height.json')
            if ext.exists() and height<1000000:
                deep=read(ext);assert not deep['pairs'] and not deep['vertical']
                out[ky]['search']+='; genus-four component H(r)<=1000000'
            if Path('four_elliptic.json').exists():
                result=read('four_elliptic.json')
                assert all(len(entry)==2 or not entry[-1] for entry in result['trace'])
                out[ky]['search']+='; rank-zero quotient excludes ordinary rational points on the reciprocal component'
                cover_file=Path('four_torsion_cover.json')
                if cover_file.exists():
                    cover=read(cover_file)
                    assert cover['row']==ky and cover['factor']==key and cover['ordinary_points']==0
                    out[ky]['search']+=f"; {cover['rational_points_on_normalization']} rational points on its smooth projective model, all boundary"
                    if Path('four_second_elliptic.json').exists():
                        second=read('four_second_elliptic.json')
                        out[ky]['search']+=f"; diagonal elliptic quotient rank 1, {second['combinations']} group points, {len(second['rational_fibres'])} split fibres"
    Path('four_rank_search.json').write_text(json.dumps(out,indent=1))
    print('Exactly ranked and searched rows')
    for ky,item in sorted(((ky,z) for ky,z in out.items() if 'g' in z),key=lambda kv:(kv[1]['g'],kv[1]['degree_r'],kv[0])):print(ky,item['g'],item['degree_r'],item['factor'],item['how'])
    rem=[z['upper'] for z in out.values() if 'g' not in z];print('Upper-bound-only rows',len(rem),'range',min(rem),max(rem))
if __name__=='__main__':main()
