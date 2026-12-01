# Test known sextuples for reflection symmetry x -> (tau-x)/(1+tau x): pairs (x,y) with equal tau=(x+y)/(1-xy).
import re, sys, itertools
from fractions import Fraction as F
from math import isqrt
sys.path.insert(0,'.')
def issq(q):
    q=F(q)
    if q<0: return False
    return isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
sexts=[]
for line in open('lit/rathbun_2001_sextuples.txt'):
    m=re.search(r'\[([^\]]+)\]',line)
    if not m: continue
    try:
        xs=[F(s.strip()) for s in m.group(1).split(',')]
    except Exception: continue
    if len(xs)==6: sexts.append(xs)
import scout_formulas as sf
for name in ['GIBBS_1999','MIXED_SIGN_DUJELLA_2009','SQUARE_DENOM']:
    for t in getattr(sf,name):
        xs=[F(x) for x in (t.split() if isinstance(t,str) else t)]
        if len(xs)==6: sexts.append(xs)
print('sextuples',len(sexts))
from collections import Counter
stats=Counter(); examples=[]
for S in sexts:
    taus={}
    for x,y in itertools.combinations(S,2):
        if x*y==1: tau=None
        else: tau=(x+y)/(1-x*y)
        taus.setdefault(tau,[]).append((x,y))
    for tau,prs in taus.items():
        # disjoint pairs count
        used=set(); k=0
        for x,y in prs:
            if x not in used and y not in used: used|={x,y}; k+=1
        if k>=2:
            strong = tau is not None and issq(1+tau*tau)
            stats[(k,strong)]+=1
            if len(examples)<15: examples.append((k,strong,tau,prs,S))
print(stats)
for e in examples[:15]: print(e[0],e[1],e[2],e[3])
# almost septuples: 7-sets Q+u+v
print('--- almost septuples')
for Q,u,v in sf.ALMOST_SEPTUPLES:
    S=[F(x) for x in Q.split()]+[F(u),F(v)]
    taus={}
    for x,y in itertools.combinations(S,2):
        tau=None if x*y==1 else (x+y)/(1-x*y)
        taus.setdefault(tau,[]).append((x,y))
    for tau,prs in taus.items():
        if len(prs)>=2: print(tau, issq(1+tau*tau) if tau is not None else '-', prs)
