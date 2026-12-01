"""Certify isolated real fibres of six independent four-mark equations."""
from exceptional_marks import *
import numpy as np
import sympy as sp
from math import prod
from superpositions_weak import grad_piezas,pieces,regular,grad_regular
V=tuple(range(7));par=sp.symbols('s:5');rng=np.random.default_rng(74471)
@lru_cache(None)
def fn(n):
    t=par[:n];y=regular(t);return sp.lambdify(t,[y,*[y.diff(x) for x in t]],'numpy',cse=True)
def equations(k):
    four=set();five=set();derived=set();other=[]
    for i in k:
        m=ALL_MARKS[i];A,B,_,_=atom(m);four|=A;five|=B
        if m[0]=='P':derived|=A;other.append(('P',m[3]))
    return [('R',b) for b in sorted((four-derived)|five)]+other
def evaluate(v,eqs,approx):
    G=[];F=[];z=0*v[0]
    for kind,b in eqs:
        if kind=='P':f=pieces(v,b);row=grad_piezas(v,b)
        elif approx:
            f,*g=fn(len(b))(*(v[i] for i in b));row=[0]*7
            for i,h in zip(b,g):row[i]=h
        else:f=regular([v[i] for i in b]);row=grad_regular(v,b)
        G.append([z+t for t in row[1:]]);F.append(f)
    return F,G
def certificate(t,sol,eqs):
    v=[t,*[Q(float(a)).limit_denominator(10**14) for a in sol]];B=2**210;rad=Q(1,2**150)
    for i in range(4):
        F,J=evaluate(v,eqs,False);step=sp.Matrix(J).inv()*sp.Matrix(F);v=[t,*(Q(round((a-b)*B),B) for a,b in zip(v[1:],step))]
    if certified_box(v,eqs,rad):return list(map(str,v))
def certified_box(v,eqs,rad):
    F,J=evaluate(v,eqs,False);iv=sp.Matrix(J).inv();N=max(sum(abs(x) for x in iv.row(i)) for i in range(6));M=max([1,*[abs(a)+rad for a in v]]);L=10000*M**8
    if N*max(abs(f) for f in F)>=rad/2 or N*L*rad>=Q(1,2):return False
    return min(abs(a) for a in v)>rad and all(abs(a-b)>2*rad and 1+a*b>2*M*rad+rad*rad for a,b in combinations(v,2))
def solve(eqs,t):
    n=48;z=rng.uniform(-.6,4,(6,n));v=np.empty((7,n));v[0]=float(t);seen=set()
    for k in range(42):
        v[1:]=z;F,J=evaluate(v,eqs,True);Y=np.array(F).T;A=np.array(J).transpose(2,0,1);valid=np.abs(np.linalg.det(A))>1e-15;step=np.zeros_like(z)
        try:step[:,valid]=np.linalg.solve(A[valid],Y[valid,:,None])[:,:,0].T
        except np.linalg.LinAlgError:return
        for j in np.flatnonzero(valid&(np.max(abs(step),axis=0)<1e-9)):
            a=v[:,j];tag=tuple(np.round(a,5))
            if tag in seen:continue
            seen.add(tag)
            if min(abs(a))<1e-5 or any(abs(x-y)<1e-5 or 1+x*y<1e-5 for x,y in combinations(a,2)):continue
            q=certificate(t,z[:,j],eqs)
            if q:return q
        z-=step/np.maximum(1,np.max(abs(step),axis=0)/2);bad=(~valid)|(np.max(abs(z),axis=0)>200);z[:,bad]=rng.uniform(-1,5,(6,sum(bad)))
def main():
    R=read('exceptional_four_local.json')+read('exceptional_multi_local.json');rows=[r for r in R if r['C']==0];out={};
    for i,r in enumerate(rows):
        eqs=equations(r['key']);assert len(eqs)==6
        for t in [Q(1,2),Q(2)]:
            sol=solve(eqs,t)
            if sol:out[','.join(map(str,r['key']))]=sol;break
        if i%20==0:print(i,len(out),flush=True);Path('exceptional_four_real.json').write_text(json.dumps(out))
    print(len(rows),len(out),flush=True);Path('exceptional_four_real.json').write_text(json.dumps(out))
read=lambda n:json.loads(Path(n).read_text())
if __name__=='__main__':
    if sys.argv[1:]==['--replay']:
        boxes=read('exceptional_four_real.json')
        for key,v in boxes.items():
            assert certified_box(list(map(Q,v)),equations(tuple(map(int,key.split(',')))),Q(1,2**150)),key
        print(len(boxes),'rational Newton boxes verified')
    else:main()
