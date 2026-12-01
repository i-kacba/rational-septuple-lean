"""Separate the three high entries on smooth rational branches at tau=infinity."""
from exceptional_infinity import *
from math import prod
P=1009

def conv(a,b,n):
    return [sum(a[j]*b[i-j] for j in range(i+1))%P for i in range(n)]
def plus(a,b):return [(x+y)%P for x,y in zip(a,b)]
def minus(a,b):return [(x-y)%P for x,y in zip(a,b)]
def scaled(a,r):return [x*r%P for x in a]
def shift(a,k):return ([0]*k+a)[:len(a)]

def residual(block,bottom,V,s,length):
    n=length;null=[0]*n;one=[1]+[0]*(n-1);tp=shift(one,1);E=[one];I={j:i for i,p in enumerate(F[2],1) for j in p}
    for j in ALL_MARKS[block][1]:
        if j==0:N,D=one,tp
        else:
            v=(V[I[j]-1]+[0]*n)[:n]
            if j in bottom:N,D=minus(one,scaled(shift(v,3),2)),plus(tp,scaled(shift(v,2),2))
            else:N,D=scaled(shift(v,2),2),one
        E=[plus(conv(D,ee,n),conv(N,ff,n)) for ee,ff in zip(E+[null],[null]+E)]
    A=E[1] if len(E)==5 else minus(E[1],E[5]);B=plus(E[0],plus(E[2],E[4]));out=minus(conv(A,A,n),scaled(conv(E[0],B,n),4))
    assert not any(out[:4]);return out[s+4]*pow(4,-1,P)%P

def seeds(edges):
    if not edges or len(set(map(tuple,edges)))!=3:return
    for ds in product((-1,1),repeat=3):
        v={0:0}
        for _ in range(3):
            for (a,b),d in zip(edges,ds):
                if a in v:v[b]=v[a]+d
                elif b in v:v[a]=v[b]-d
        if len(v)==4:yield tuple(v[i] for i in range(4))

def corrections(edges,base,Fval):
    h={0:0}
    for _ in range(3):
        for (a,b),f in zip(edges,Fval):
            diff=-f*pow((2*(base[b]-base[a]))%P,-1,P)%P
            if a in h:h[b]=(h[a]+diff)%P
            elif b in h:h[a]=(h[b]-diff)%P
    return [h[i] for i in range(1,4)]

def jet(row,bottom,base,depth,early=True):
    edges=graph(row,bottom);V=[[v%P] for v in base[1:]]
    for s in range(depth+1):
        err=[residual(m,bottom,V,s,s+5) for m in row]
        if s==0:assert err==[0,0,0]
        else:
            for w,h in zip(V,corrections(edges,base,err)):w.append(h)
        if early and len(set(tuple(v) for v in [[0]*(s+1),*V]))==4:return V
    return V

if __name__=='__main__':
    rows=json.loads(Path('exceptional_infinity.json').read_text());stats=Counter()
    for r in rows:
        if r['Cinc']>1:continue
        tree=None
        if r['infinity']:
            b,v,e=r['infinity'][0];tree=[b,v,0]
        else:
            for b,e in r['stars']:
                for v in seeds(e):
                    vs=jet(r['key'],b,v,4)
                    if len(set(tuple(q) for q in [[0]*len(vs[0]),*vs]))==4:
                        tree=[b,v,len(vs[0])-1,vs];break
                if tree:break
        r['smooth_boundary']=tree;stats[r['Cinc'],None if tree is None else tree[2]]+=1
    print(stats);Path('exceptional_jet_rows.json').write_text(json.dumps(rows))
