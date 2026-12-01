"""For a genuine anchored orbit, solve the remaining two coordinates of each mirror marking by exact elimination."""
from exceptional_reflection import *
from mw_search import p,sq as gsq,Q as GQ
from superpositions_weak import square
from fractions import Fraction
from math import gcd
from itertools import product
b=p('b');c=p('a'); va=p('a');vb=p('b') # a is the higher-priority variable eliminated first
def roots(poly,v):
    if not poly or poly.poldegree(v)<=0:return []
    return [Q(str(-f.polcoef(0,v)/f.polcoef(1,v))) for f in p.factor(poly)[0] if f.poldegree(v)==1]
def get_poly(idx,t,known):
    A=[(t,1),(known,1),((t-known)/(1+t*known),1),(b,1),(t-b,1+t*b),(c,1),(t-c,1+t*c)]
    E=[p(1)]
    for j in ALL_MARKS[idx][1]:
        n,d=A[j];E=[d*x+n*y for x,y in zip(E+[0],[0]+E)]
    return (E[1]-(E[5] if len(E)==6 else 0))**2-4*E[0]*(E[0]+E[2]+E[4])
def folds(t,a,z):
    if not z or not 1+t*z:return None
    Z=(t-z)/(1+t*z);vs=(t,a,(t-a)/(1+t*a),z,Z)
    if len(set(vs))!=5 or not all(vs) or not all(square(1+x*y) for x,y in combinations(vs,2)):return None
    return vs
def solve(R,t,a,polys):
    polys=list(polys);bconstraints=[F for F in polys if F and F.poldegree(va)==0]
    if not bconstraints:
        bconstraints=[p.polresultant(F,H,va) for F,H in combinations(polys,2) if F and H]
    B=p(0)
    for f in bconstraints:B=p.gcd(B,f)
    if not B:return 'exceptional elimination',[]
    hits=[]
    for xx in roots(B,vb):
        vs=folds(t,a,xx)
        if not vs:continue
        C=p(0)
        for F in polys:C=p.gcd(C,F.subst(vb,p(str(xx))))
        if not C:return 'positive fibre',hits
        for z in roots(C,va):
            if not z or not 1+t*z:continue
            Z=(t-z)/(1+t*z);v=(*vs,z,Z)
            if len(set(v))==7 and all(v) and all(square(1+x*y) for x,y in combinations(v,2)):hits.append(list(map(str,v)))
    return 'complete',hits
def seeds():
    out=set()
    for den in range(2,51):
        for num in range(1,den):
            if gcd(num,den)>1:continue
            u=Q(num,den);f=2*u/(1-u*u)
            if f>=1:continue
            s=2*f/(1+f*f);k=(1-f*f)/(1+f*f);t=s/k;S=p(str(s));E=p.ellinit([0,-1,0,-S*S,S*S]);P=p([0,S]);
            aa={(s-1)*(s*s-4*s-4)/(k*(s-2)**2)}
            for n in (3,5):
                U=p.ellmul(E,P,n)
                if len(U)==2:aa.add((s*s-Q(str(U[0])))/(s*k))
            for a in aa:
                if max(a.numerator.bit_length(),a.denominator.bit_length())>90 or not 1+t*a:continue
                A=(t-a)/(1+t*a)
                if not all((a,A,t)) or len({a,A,t})<3 or any(not square(1+x*y) or not 1+x*y for x,y in combinations((a,A,t),2)):continue
                out.update([(t,a),(t,A)])
    return sorted(out)
def main():
    data=json.loads(Path('exceptional_jet_rows.json').read_text());rr=[r for r in data if r['Cinc']<=1];st=Counter();res={};se=seeds();print('axes',len(set(t for t,a in se)),'rooted fibres',len(se),flush=True)
    for ix,(t,a) in enumerate(se):
        poly={i:get_poly(i,p(str(t)),p(str(a))) for i in sorted({i for r in rr for i in r['key']})}
        for r in rr:
            k=tuple(r['key']);kind,h=solve(k,t,a,[poly[i] for i in k]);st[r['Cinc'],kind]+=1;res.setdefault(k,Counter())[kind]+=1
            if h:print('SEPTUPLE',h,flush=True)
        if ix%25==0:print(ix,st,flush=True)
    print(st);Path('exceptional_fibre_results.json').write_text(json.dumps({','.join(map(str,k)):v for k,v in res.items()}))
if __name__=='__main__':main()
