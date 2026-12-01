"""Smooth rational places over tau=infinity for three reflected regularity marks."""
from exceptional_reflection import *
import itertools
def graph(row,bottom):
    B={0,*bottom};orb={0:0}
    for i,pair in enumerate(F[2],1):
        for j in pair:orb[j]=i
    edges=[]
    for m in row:
        b=set(ALL_MARKS[m][1]);bb=sorted(B&b);hh=b-B
        if len(bb)==2:edges.append(tuple(sorted(orb[j] for j in bb)))
        elif len(b)==5 and len(bb)==4:edges.append((0,orb[next(iter(hh))]))
        else:return None
    return edges

def tree_jet(edges):
    if edges is None:return
    for order in permutations(range(4)):
        if all(abs(order[i]-order[j])==1 for i,j in edges) and len(set(edges))==3:
            return tuple(z-order[0] for z in order)

if __name__=='__main__':
    rows=json.loads(Path('exceptional_mirror_local.json').read_text());summary=Counter()
    for r in rows:
        if r['Cinc']>1:continue
        smooth=[];stars=[]
        for bottom in product(*F[2]):
            edges=graph(r['key'],bottom);t=tree_jet(edges)
            if t:smooth.append([bottom,t,edges])
            elif edges and len(set(edges))==3 and any(sum(i in e for e in edges)==3 for i in range(4)):stars.append([bottom,edges])
        r['infinity']=smooth;r['stars']=stars;summary[r['Cinc'],bool(smooth),bool(stars)]+=1
    print(summary);print('sample',next((r['key'],r['infinity'][0]) for r in rows if r['Cinc']==0 and r['infinity']));Path('exceptional_infinity.json').write_text(json.dumps(rows))
