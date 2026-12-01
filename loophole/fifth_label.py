# For a fixed sextuple design (anchor alpha, 4 labels), find 5th monomial labels needing fewest NEW conditions.
import itertools
def canon(v):
    for c in v:
        if c>0: return v
        if c<0: return tuple(-x for x in v)
    return v
def conds(alpha,labs):
    C=set([canon(alpha)])
    for l in labs: C.add(canon(l))
    for l1,l2 in itertools.combinations(labs,2): C.add(canon(tuple(p+q-r for p,q,r in zip(l1,l2,alpha))))
    return C
designs={
 # variables (q,n,a): paper 153 labels q,1/q,an,a/n ; anchor a
 'p153 (q,n,a)': ((0,0,1),[(1,0,0),(-1,0,0),(0,1,1),(0,-1,1)]),
 # variables (q0,p,w): paper 75 labels ap,q0,1/(pq0),1/q0 with a=w/(pq0)
 'p75 (q0,p,w)': ((-1,-1,1),[(-1,0,1),(1,0,0),(-1,-1,0),(-1,0,0)]),
 # R design minus label 1, variables (a,b,c)
 'R (a,b,c)': ((1,0,0),[(0,1,0),(1,-1,0),(0,0,1),(1,0,-1)]),
}
Z=(0,0,0)
for name,(alpha,labs) in designs.items():
    C0=conds(alpha,labs); C0n={v for v in C0 if v!=Z}; zero0=Z in C0
    best=[]
    for l in itertools.product(range(-3,4),repeat=3):
        if l in labs or l==alpha: continue
        C=conds(alpha,labs+[l]); zero=Z in C
        new={v for v in C if v!=Z}-C0n
        extra=len(new)+(1 if zero and not zero0 else 0)
        best.append((extra,l,sorted(new),zero))
    best.sort()
    print(name,'sextuple conds',sorted(C0n),'k=2' if zero0 else 'kfree')
    for b in best[:6]: print('   5th label',b[1],'extra conds',b[0],b[2],'(forces k=2)' if b[3] and not zero0 else '')
