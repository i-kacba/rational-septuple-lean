# Independent check of the C=0 claim for census row 0,48,596:
#   P(0;12;34|56), P(1;03;24|56), R5(0,1,2,3,5)
from sympy import symbols, expand, prod, simplify
from itertools import combinations
a,b,c,d,e,f=symbols('a b c d e f')
q=lambda x,y:1+x*y
def s(V,k): return sum(prod(t) for t in combinations(V,k))
R4=lambda a,b,c,d:(a+b-c-d)**2-4*q(a,b)*q(c,d)
def R5(V): return (s(V,1)-s(V,5))**2-4*(1+s(V,2)+s(V,4))
print('R4 symmetric form:', expand(R4(a,b,c,d)-(s([a,b,c,d],1)**2-4*(1+s([a,b,c,d],2)+s([a,b,c,d],4))))==0)
print('R4 triple row:', expand((d-a-b-c-2*a*b*c)**2-4*q(a,b)*q(a,c)*q(b,c)-R4(a,b,c,d))==0)
print('R5 triple-pair row:', expand((a*b*c*d*e+2*a*b*c+a+b+c-d-e)**2-4*q(a,b)*q(a,c)*q(b,c)*q(d,e)-R5([a,b,c,d,e]))==0)
M=a*b*c*d; L=(M-1)**2; N=s([a,b,c,d],1)*(M+1)+2*s([a,b,c,d],3)
bp=prod(q(x,y) for x,y in combinations([a,b,c,d],2))
print('R5 board row:', expand((L*e-N)**2-4*bp-L*R5([a,b,c,d,e]))==0)
p_,q_=symbols('p q')
print('Piezas singleton identity:', expand((1+2*p_+p_*q_)**2-4*(1+p_)**2*(1+q_)-((p_*q_-1)**2-4*(1+p_)*(1+q_)))==0)
# ---- F2 span ----
E=[(i,j) for i in range(7) for j in range(i+1,7)]
idx={e:k for k,e in enumerate(E)}
def ed(x,y): return idx[(min(x,y),max(x,y))]
def mask(edges): 
    m=0
    for x,y in edges: m^=1<<ed(x,y)
    return m
rows=[]
def R4rows(B,tag):
    a_,b_,c_,d_=B
    for (u,v),(w,z) in [((a_,b_),(c_,d_)),((a_,c_),(b_,d_)),((a_,d_),(b_,c_))]:
        rows.append((mask([(u,v),(w,z)]),f'{tag}:pair{u}{v}|{w}{z}'))
    for om in B:
        T=[x for x in B if x!=om]
        rows.append((mask(list(combinations(T,2))),f'{tag}:tri{T}'))
def R5rows(B,tag):
    for pr in combinations(B,2):
        T=[x for x in B if x not in pr]
        rows.append((mask(list(combinations(T,2))+[pr]),f'{tag}:tp{T}|{pr}'))
    for om in B:
        Q=[x for x in B if x!=om]
        rows.append((mask(list(combinations(Q,2))),f'{tag}:board{Q}'))
def Prows(sp,fifths,match,tag):
    (A,B),(C,D)=match; e_,f_=fifths
    rows.append((mask([(A,B)]),f'{tag}:single{A}{B}'))
    rows.append((mask([(C,D)]),f'{tag}:single{C}{D}'))
    rows.append((mask([(e_,f_)]),f'{tag}:single{e_}{f_}'))
    R5rows([A,B,C,D,e_],tag+':R5e'); R5rows([A,B,C,D,f_],tag+':R5f')
    R4rows([A,B,e_,f_],tag+':R4ab'); R4rows([C,D,e_,f_],tag+':R4cd')
Prows(0,(1,2),((3,4),(5,6)),'P0')
Prows(1,(0,3),((2,4),(5,6)),'P1')
R5rows([0,1,2,3,5],'X')
# gaussian elimination tracking combinations
basis={}  # top bit -> (mask, set of row indices)
for i,(m,tag) in enumerate(rows):
    comb={i}
    while m:
        t=m.bit_length()-1
        if t in basis:
            bm,bc=basis[t]; m^=bm; comb^=bc
        else:
            basis[t]=(m,comb); break
rank=len(basis)
print('rows',len(rows),'rank',rank)
def express(h):
    m=1<<h; comb=set()
    while m:
        t=m.bit_length()-1
        if t not in basis: return None
        bm,bc=basis[t]; m^=bm; comb^=bc
    return comb
missing=[E[h] for h in range(21) if express(h) is None]
print('singletons not in span:',missing)
sizes=[len(express(h)) for h in range(21) if express(h) is not None]
print('combination sizes:',sizes)
