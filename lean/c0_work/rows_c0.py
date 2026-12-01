import csv, ast, json, sys
from itertools import combinations
rows_tsv=list(csv.DictReader(open('regconf/superpositions_table.tsv'),delimiter='\t'))
c0=[r for r in rows_tsv if r['C_inc'].strip()=='0']
print('C_inc=0 rows:',len(c0))
E=[(i,j) for i in range(7) for j in range(i+1,7)]
idx={e:k for k,e in enumerate(E)}
def ek(i,j): return idx[(min(i,j),max(i,j))]
def m_of(edges):
    m=0
    for i,j in edges: m^=1<<ek(i,j)
    return m
def rows_for(marks, use_induced=False):
    R=[]
    def R5(B):
        B=sorted(B)
        for pr in combinations(B,2):
            T=[x for x in B if x not in pr]; R.append(m_of(list(combinations(T,2))+[pr]))
        for om in B:
            Q=[x for x in B if x!=om]; R.append(m_of(list(combinations(Q,2))))
    def R4(B):
        B=sorted(B); a,b,c,d=B
        for (u,v),(w,z) in [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]: R.append(m_of([(u,v),(w,z)]))
        for om in B:
            T=[x for x in B if x!=om]; R.append(m_of(list(combinations(T,2))))
    for mk in marks:
        if mk[0]=='P':
            _,sp,(e,f),((a,b),(c,d))=mk
            R.append(m_of([(a,b)])); R.append(m_of([(c,d)])); R.append(m_of([(e,f)]))
            R5([a,b,c,d,e]); R5([a,b,c,d,f])
            if use_induced: R4([a,b,e,f]); R4([c,d,e,f])
        elif mk[0]=='4': R4(list(mk[1]))
        elif mk[0]=='5': R5(list(mk[1]))
        elif mk[0]=='D':
            _,s,(u,v,w)=mk
            B=[x for x in range(7) if x not in (s,u,v,w)]
            R5(B+[u,v]); R5(B+[u,w]); R5(B+[v,w])
        else: raise Exception('unknown mark '+str(mk))
    return R
def rank_missing(R):
    basis={}
    for m in R:
        while m:
            t=m.bit_length()-1
            if t in basis: m^=basis[t]
            else: basis[t]=m; break
    miss=[]
    for h in range(21):
        m=1<<h
        while m:
            t=m.bit_length()-1
            if t not in basis: miss.append(E[h]); break
            m^=basis[t]
    return len(basis),miss
out=[]
for r in c0:
    marks=ast.literal_eval(r['marks'])
    rk,miss=rank_missing(rows_for(marks))
    rk2,miss2=rank_missing(rows_for(marks,True))
    kinds=''.join(sorted(set(m[0] for m in marks)))
    print(r['IDs'],'D=',r['nominal_D'],kinds,'rank',rk,'missing',miss,'| with induced R4: rank',rk2,len(miss2))
    out.append({'ids':r['IDs'],'marks':marks,'D':r['nominal_D'],'rank':rk,'rank_induced':rk2,'genus':r['genus']})
json.dump(out,open('lean/c0_work/c0_rows.json','w'),default=str)
