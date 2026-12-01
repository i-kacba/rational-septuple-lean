# Check whether all excess-1 septuple designs share the GL-invariant of design (R).
import ast, itertools, sys
from sympy import Matrix
def inv(C):
    C=[list(v) for v in C]
    n=len(C[0])
    # project to rank-3 lattice: use Smith/hermite basis via sympy
    M=Matrix(C).T  # n x 7
    r=M.rank()
    dets=[]
    # all r-subsets: gcd of r x r minors normalized
    for S in itertools.combinations(range(len(C)),r):
        sub=Matrix([C[i] for i in S])
        # r x n; compute gcd of r x r minors (lattice volume)
        from math import gcd
        g=0
        for cols in itertools.combinations(range(n),r):
            g=gcd(g,int(sub.extract(list(range(r)),list(cols)).det()))
        dets.append(g)
    # normalize by the gcd of all (lattice covolume)
    from math import gcd
    G=0
    for d in dets: G=gcd(G,d)
    return tuple(sorted(d//G for d in dets))
R=[(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,0,-1),(0,1,-1),(1,-1,-1)]
I0=inv(R); print('R invariant',I0)
for fn in sys.argv[1:]:
    cnt=0; same=0; other=set()
    for line in open(fn):
        if not line[0].isdigit(): continue
        parts=line.split(' ',6)
        # last field is tuple of condition vectors
        C=ast.literal_eval(line[line.rindex(' (('):].strip()) if ' ((' in line else None
        if C is None: continue
        cnt+=1
        I=inv(C)
        if I==I0: same+=1
        else: other.add(I)
    print(fn,cnt,'same as R:',same,'other invariants:',len(other))
