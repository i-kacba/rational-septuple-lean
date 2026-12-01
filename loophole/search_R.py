# Search problem (R): {1,a,mu,nu} G2-ratio 4-clique + one matching product in G2.
import sys, itertools, time
from multiprocessing import Pool
from fractions import Fraction as Fr
from math import gcd
def H(q): return max(abs(q.numerator),q.denominator)
def work(a):
    from g2tools import quartic_for, g, inG2, pari
    from ecq import issq
    out=[]
    try:
        Q=quartic_for(a)
        r=pari.ellrank(Q.E)
        rk=int(r[0]); gens=list(r[3])
        if rk==0 or len(gens)==0: return (str(a),rk,0,[])
        B={1:10,2:5,3:3,4:2}.get(len(gens),1)
        E=Q.E
        tors=pari.elltors(E); tp=list(tors[2]) if int(tors[0])>1 else []
        T=[pari('[0]')]
        for gt in tp:
            o=int(pari.ellorder(E,gt)); T=[pari.elladd(E,t0,pari.ellmul(E,gt,k)) for t0 in T for k in range(o)]
        mus=set()
        for co in itertools.product(range(-B,B+1),repeat=len(gens)):
            P=pari('[0]')
            for cc,G in zip(co,gens):
                if cc: P=pari.elladd(E,P,pari.ellmul(E,G,cc))
            for t0 in T:
                uv=Q.to_uv(pari.elladd(E,P,t0))
                if uv is None: continue
                u=uv[0]
                if u*u+2*u-1==0: continue
                mu=abs(g(u))
                if mu==0: continue
                mus.add(mu)
        mus=[m for m in mus if m not in (1,abs(a))]
        mus.sort(key=H)
        for i in range(len(mus)):
            for j in range(i+1,len(mus)):
                m1,m2=mus[i],mus[j]
                if issq((m1*m1+m2*m2)/2):
                    # 4-clique {1,a,m1,m2}
                    mt=[issq((1+t*t)/2) for t in (a/(m1*m2), m1/(a*m2), m2/(a*m1))]
                    out.append((str(m1),str(m2),mt))
        return (str(a),rk,len(mus),out)
    except Exception as ex:
        return (str(a),-1,0,[repr(ex)])
if __name__=='__main__':
    M=int(sys.argv[1]); np_=int(sys.argv[2])
    from g2tools import g
    seen=set(); As=[]
    for q in range(1,M+1):
        for p in range(-M,M+1):
            if gcd(p,q)!=1: continue
            m=Fr(p,q)
            if m*m+2*m-1==0: continue
            a=abs(g(m))
            if a==0 or a==1: continue
            key=min(a,1/a)
            if key in seen: continue
            seen.add(key); As.append(key)
    As.sort(key=H)
    print('num a',len(As),flush=True)
    t0=time.time()
    with Pool(np_) as pool:
        for res in pool.imap_unordered(work,As,chunksize=1):
            a,rk,n,out=res
            print("RES",a,rk,n,out,flush=True)
    print('done',time.time()-t0,flush=True)
