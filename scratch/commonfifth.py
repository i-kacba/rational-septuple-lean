import re, itertools, sys
from fractions import Fraction as F
from math import isqrt
sys.path.insert(0,'.')
import scout_formulas as sf
sq=lambda q: q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
rt=lambda q: F(isqrt(q.numerator),isqrt(q.denominator))
sexts=[]
for line in open('lit/rathbun_2001_sextuples.txt'):
    m=re.search(r'\[([^\]]+)\]',line)
    if m:
        try: xs=[F(s.strip()) for s in m.group(1).split(',')]
        except Exception: continue
        if len(xs)==6: sexts.append(xs)
for name in ['GIBBS_1999','MIXED_SIGN_DUJELLA_2009','SQUARE_DENOM']:
    for t in getattr(sf,name): sexts.append([F(x) for x in t.split()])
def fifths(q):
    P=q[0]*q[1]*q[2]*q[3]
    if P==1: return []
    s1=sum(q); s3=sum(x*y*z for x,y,z in itertools.combinations(q,3))
    R=1
    for x,y in itertools.combinations(q,2): R*=x*y+1
    r=rt(R)
    return [(s1*(P+1)+2*s3+sg*2*r)/(P-1)**2 for sg in (1,-1)]
hits=0; zero_both=0; cnt=0
for S in sexts:
    fq={}
    for Q in itertools.combinations(range(6),4):
        fq[Q]=fifths([S[i] for i in Q])
    for Q1,Q2 in itertools.combinations(fq,2):
        if len(set(Q1)|set(Q2))!=6: continue
        cnt+=1
        common=set(fq[Q1])&set(fq[Q2])
        for x in common:
            if x==0: zero_both+=1; continue
            if x in S: continue
            T=S+[x]
            ok=x not in S and all(sq(u*v+1) for u,v in itertools.combinations(T,2))
            hits+=1; print('COMMON',[str(t) for t in S],'x=',x,'septuple',ok,flush=True)
print('sextuples',len(sexts),'covering pairs',cnt,'nonzero common',hits,'zero common (boundary type)',zero_both)
