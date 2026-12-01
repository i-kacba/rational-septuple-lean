from sympy import factorint, isprime
def issq(x,p): return any((u*u-x)%p==0 for u in range(p))
def split(A,p):
    for r in range(p):
        c = (3*r*r-4)%p==0 if A else (r*r+4)%p==0
        if c and issq((1+r)%p,p) and issq((1-r)%p,p): return True
    return False
def allowed(A,d):
    if d<=1 or d%24!=1: return False
    f=factorint(d)
    if any(e>1 for e in f.values()): return False
    return all(p>3 and split(A,p) for p in f)
for A,bound in [(True,193),(False,769)]:
    bad=[d for d in range(2,bound) if allowed(A,d)]
    first=next(d for d in range(2,5000) if allowed(A,d))
    print('A=',A,'allowed below bound:',bad,' first allowed:',first)
    # certificate plan: for each d<bound, d%24==1, squarefree, primes>3: a failing prime
    plan={}
    for d in range(2,bound):
        if d%24!=1: continue
        f=factorint(d)
        if any(e>1 for e in f.values()): plan[d]='not squarefree'; continue
        bp=[p for p in f if not (p>3 and split(A,p))]
        plan[d]=('bad prime',bp[0]) if bp else 'ALLOWED'
    print(plan)
