from itertools import combinations
E=[(i,j) for i in range(7) for j in range(i+1,7)]
idx={e:k for k,e in enumerate(E)}
def ek(i,j): return idx[(min(i,j),max(i,j))]
def mask(es): 
    m=0
    for i,j in es: m^=1<<ek(i,j)
    return m
def r5rows(B):
    rows=[]
    for pr in combinations(B,2):
        T=[k for k in B if k not in pr]
        rows.append(mask(list(combinations(T,2))+[pr]))
    for om in B:
        rows.append(mask(list(combinations([k for k in B if k!=om],2))))
    return rows
def r4rows(B):
    a,b,c,d=B
    rows=[mask([(a,b),(c,d)]),mask([(a,c),(b,d)]),mask([(a,d),(b,c)])]
    for om in B:
        rows.append(mask(list(combinations([k for k in B if k!=om],2))))
    return rows
def rank(rows):
    basis={}
    for m in rows:
        while m:
            t=m.bit_length()-1
            if t in basis: m^=basis[t]
            else: basis[t]=m; break
    return len(basis), basis
orbits=[(1,2),(3,4),(5,6)]
for name,match in [('I',((2,4),(5,6))),('II',((2,5),(4,6)))]:
    rows=[]
    for a,b in orbits: rows+= [mask([(0,a)]), mask([(0,a),(0,b)])]
    for (a,b),(c,d) in combinations(orbits,2):
        rows+=[mask([(a,c),(b,d),(0,a),(0,c)]), mask([(a,d),(b,c),(0,a),(0,c)])]
    (a,b),(c,d)=match
    rows+=[mask([(a,b)]),mask([(c,d)]),mask([(1,3)])]
    rows+=r5rows([1,2,4,5,6])+r5rows([2,3,4,5,6])
    print(name,'rank without induced R4:',rank(rows)[0])
    rows2=rows+r4rows([a,b,1,3])+r4rows([c,d,1,3])
    print(name,'rank with induced R4:',rank(rows2)[0])
    # without Piezas singletons but with R4
    rows3=[r for r in rows if r not in (mask([(a,b)]),mask([(c,d)]),mask([(1,3)]))]
    print(name,'rank w/o piezas singletons, w/o R4:',rank(rows3)[0])
