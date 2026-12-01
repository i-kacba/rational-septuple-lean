import sys, itertools
from fractions import Fraction as Fr
from coupling75 import fibre, xl, pari, issq
from check7 import check
def run(q0,B=3):
    q0=Fr(q0); Q,D,pval=fibre(q0); E=Q.E
    r=pari.ellrank(E); gens=list(r[3])
    tors=pari.elltors(E); tp=list(tors[2]) if int(tors[0])>1 else []
    T=[pari('[0]')]
    for gt in tp:
        o=int(pari.ellorder(E,gt)); T=[pari.elladd(E,t0,pari.ellmul(E,gt,k)) for t0 in T for k in range(o)]
    pts=[]
    for co in itertools.product(range(-B,B+1),repeat=min(len(gens),2)):
        P=pari('[0]')
        for cc,G in zip(co,gens):
            if cc: P=pari.elladd(E,P,pari.ellmul(E,G,cc))
        for t0 in T: pts.append(pari.elladd(E,P,t0))
    stats={}
    for ti,Tsh in enumerate(T):
        for eps in (1,-1):
            good=gen=tot=0; ex=None
            for P1 in pts:
                W=pari.elladd(E,pari.ellmul(E,P1,eps),Tsh)
                p=pval(P1); w=pval(W)
                if p in (None,0) or w in (None,0): continue
                a=w/(p*q0); tot+=1
                if a==0 or not issq(D*(1+a*a)): continue
                good+=1
                S=[a,-1/a,xl(a,a*p),xl(a,q0),xl(a,1/(p*q0)),xl(a,1/q0)]
                if len(set(S))==6 and 0 not in S:
                    gen+=1; ex=S
            if good: stats[(ti,eps)]=(good,tot,gen,ex)
    return stats
for q0 in sys.argv[1:]:
    st=run(q0)
    for k,v in st.items():
        if v[0]==v[1] or v[2]>0: print(q0,k,'good',v[0],'/',v[1],'genuine sextuples',v[2], [str(x) for x in v[3]] if v[3] else '')
