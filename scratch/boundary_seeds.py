# Dump boundary seeds: sextuple S with two sub-quadruples Q1,Q2 (|Q1∩Q2|=2) both having regular fifth 0.
import itertools, json
exec(open('commonfifth.py').read().split('hits=0')[0])
def piezas(q):
    a,b,c,d=q
    out=[]
    for (i,j),(k,l) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        P=q[0]*q[1]*q[2]*q[3]
        if (P-3)**2==4*(q[i]*q[j]+q[k]*q[l]+3): out.append(((i,j),(k,l)))
    return out
seeds=[]
for S in sexts:
    fq={Q:fifths([S[i] for i in Q]) for Q in itertools.combinations(range(6),4)}
    for Q1,Q2 in itertools.combinations(fq,2):
        if len(set(Q1)|set(Q2))!=6: continue
        if 0 in fq[Q1] and 0 in fq[Q2]:
            pz=[(Q,piezas([S[i] for i in Q])) for Q in fq if piezas([S[i] for i in Q])]
            seeds.append({'S':[str(x) for x in S],'Q1':Q1,'Q2':Q2,'other_fifth_Q1':[str(x) for x in fq[Q1] if x!=0],'other_fifth_Q2':[str(x) for x in fq[Q2] if x!=0],'piezas_quadruples':[[list(Q),p] for Q,p in pz]})
json.dump(seeds,open('boundary_seeds.json','w'),indent=0)
print(len(seeds),'seeds;', len({tuple(s['S']) for s in seeds}),'distinct sextuples;', sum(1 for s in seeds if s['piezas_quadruples']),'with a Piezas quadruple')
