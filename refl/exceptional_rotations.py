"""Pool original, rotated and sign-reversed entries, then enumerate 7-sets with at most one bad pair."""
from exceptional_marks import Path,json,Q,Counter,combinations
from superpositions_weak import catalog,square
from math import isqrt
def mix(vals):
    base={Q(0),*vals};strong=sorted(v for v in base if v and square(1+v*v))
    if not strong:return (),(),0,0
    pool=set(base);chart=[base]
    for s in strong:
        U={(x-s)/(1+s*x) for x in base if 1+s*x};pool.update(U);chart.append(U)
    charts=[v for S in chart for v in (S,{-x for x in S})]
    univ=sorted((pool|{-x for x in pool})-{0});n=len(univ);adj=[0]*n
    for i,j in combinations(range(n),2):
        if square(1+univ[i]*univ[j]):adj[i]|=1<<j;adj[j]|=1<<i
    hits=[];near=set()
    def grow(S,V,k,failed=False):
        if k==0:
            out=tuple(univ[i] for i in S)
            if any(set(out)<=c for c in charts):return
            if failed:near.add(min(out,tuple(-x for x in reversed(out))))
            else:
                assert len(set(out))==7 and all(out) and all(square(1+x*y) for x,y in combinations(out,2));hits.append(out)
            return
        while V.bit_count()>=k:
            bit=V&-V;i=bit.bit_length()-1;V^=bit;grow(S+[i],V&adj[i],k-1,failed)
    allmask=(1<<n)-1;grow([],allmask,7)
    for i,j in combinations(range(n),2):
        if not (adj[i]>>j)&1:grow([i,j],adj[i]&adj[j],5,True)
    return hits,near,len(strong),n
def main():
    sets={};root=Path('..');seeds=json.loads((root/'boundary_seeds.json').read_text())
    for s in seeds:sets.setdefault(tuple(sorted(map(Q,s['S']))),set()).add('boundary')
    for s in json.loads((root/'nearfam/census.json').read_text()):
        if len(s['failures'])==1:sets.setdefault(tuple(sorted(map(Q,s['entries']))),set()).add('near')
    for _,vs in catalog():sets.setdefault(tuple(sorted(vs)),set()).add('catalog')
    count=Counter();res={};hits=set()
    for v,kinds in sets.items():
        h,n,cent,num=mix(v);hits.update(h)
        for k in kinds:
            count[k,'input']+=1;count[k,'has strong']+=bool(cent);count[k,'strong centers']+=cent;count[k,'near incidences']+=len(n)
        for t in n:res.setdefault(t,set()).update(kinds)
    print('counts',count,'distinct mixed near sets',len(res),'septuples',len(hits))
    Path('exceptional_rotation_points.json').write_text(json.dumps({'near':[dict(x=list(map(str,t)),sources=sorted(s)) for t,s in sorted(res.items())],'septuples':[list(map(str,t)) for t in sorted(hits)]}))
if __name__=='__main__':main()
