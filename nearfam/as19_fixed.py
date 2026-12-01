from itertools import combinations, product
from fractions import Fraction as F
from pathlib import Path
import sys

from cypari2 import Pari

DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parent))
from scout_formulas import check

P=Pari()
P.allocatemem(128_000_000,1_000_000_000,silent=True)
z=P('z'); A=P('A'); m=P('m'); r=P('13/44')
rA=P('207/44'); rM=P('-589/3519')


def phi(D,*xs):
    es=[1]+[0]*6
    for x in xs:
        for j in range(6,0,-1):
            es[j]+=x*es[j-1]
    if len(xs)==6:
        return (es[1]*D**4-es[5])**2*D**2-4*(D**6+es[6])*(D**6+es[2]*D**4+es[4]*D**2+es[6])
    if len(xs)==5:
        return (es[1]*D**4-es[5])**2-4*(D**10+es[2]*D**8+es[4]*D**6)
    return (es[1]**2-4*(D**2+es[2]))*D**2-4*es[4]


def assign(p,a0,m0):
    return P.subst(P.subst(p,A,a0),m,m0)


def component(f):
    print('numerator degree ',int(f.numerator().poldegree(A)),int(f.numerator().poldegree(m)),flush=True)
    facs=f.numerator().factor()[0]
    output=[]
    for f in facs:
        print('factor degrees',int(f.poldegree(A)),int(f.poldegree(m)),assign(f,rA,rM)==0,flush=True)
        if not assign(f,rA,rM):
            output.append(f)
    assert len(output)==1
    return output[0]


def main():
    p=r*r-1
    Delta=p-A*A*m*m
    D=A*Delta**2
    s0=2*A*A*m-p-A*A*m*m
    t0=Delta+m*(s0-Delta)
    def c(u):
        return u**2-Delta**2
    x0=c(s0)
    x1=c(r*s0+A*t0)
    xm=c(r*s0-A*t0)
    ap=A*D; bp=p*Delta**2
    x2=2*(ap+bp)+(4*r*r-2)*x1-x0
    seq=[ap,bp,xm,x0,x1,x2]
    vals=[assign(v,rA,rM)/assign(D,rA,rM) for v in seq]
    print('control',tuple(vals),flush=True)
    p6=component(phi(D,*seq))
    f=phi(D,xm,x0,x1,z)
    q=phi(D,A*D,xm,x2,x0,z)
    R=f.polresultant(q,z)
    closer=component(R)
    rr=p6.polresultant(closer,m)
    assert rr and rr.poldegree(A)>0
    refac=rr.factor()
    print('resultant A factor degrees',[(int(f.poldegree(A)),int(e)) for f,e in zip(*refac)],flush=True)
    roots=P.nfroots(None,rr)
    print('rational A values',roots,flush=True)
    output=set()
    for a in roots:
        if not a or a*a==r*r-1:
            continue
        h=P.gcd(P.subst(p6,A,a),P.subst(closer,A,a))
        if not h:
            print('unclassified whole m fiber',a,flush=True); continue
        if h.poldegree(m)<=0:
            continue
        for mi in P.nfroots(None,h):
            try:
                delta=assign(D,a,mi)
                if not delta: continue
                xs=[assign(v,a,mi)/delta for v in seq]
                if not all(xs) or len(set(map(str,xs)))!=6 or check(list(map(lambda u:F(str(u)),xs))):
                    continue
                qr=P.gcd(assign(f,a,mi),assign(q,a,mi))
                if not qr or qr.poldegree(z)<=0:
                    continue
                for zscaled in P.nfroots(None,qr):
                    z0=zscaled/delta
                    if not z0 or any(z0==x for x in xs):
                        continue
                    vals=tuple(F(str(x)) for x in xs+[z0]); bad=check(vals)
                    print('return',str(a),str(mi),len(bad),vals,flush=True)
                    if len(bad)<=1:
                        output.add(min(tuple(sorted(vals)),tuple(sorted(-x for x in vals))))
            except (ArithmeticError,ValueError) as e:
                print('pole',a,mi,str(e)[:150],flush=True)
    print('admissible almost/septuples',len(output),flush=True)


if __name__=='__main__':
    main()
