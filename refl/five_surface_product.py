"""First-kind differentials from three elliptic quotients of a fixed four-entry product."""
import json
from itertools import combinations
from math import prod
from pathlib import Path
from flint import nmod_mat as Mat, nmod_poly as Poly


def regular(v,one):
    s=sum(v)-(prod(v) if len(v)==5 else 0)
    return s*s-4*(one+sum(a*b for a,b in combinations(v,2))+sum(prod(q) for q in combinations(v,4)))


def gradient(x,b):
    out=[0]*7
    for j in b:
        others=[x[i] for i in b if i!=j]
        lin=sum(x[i] for i in b)-(prod(x[i] for i in b) if len(b)==5 else 0)
        out[j]=2*lin*(1-(prod(others) if len(b)==5 else 0))-4*(sum(others)+sum(prod(t) for t in combinations(others,3)))
    return out


def product_fibre(x,blocks,four,p):
    M=prod(x[j] for j in four)%p
    if M in (0,1):return
    grad=[gradient(x,b) for b in blocks]
    grad.append([prod(x[i] for i in four if i!=j) if j in four else 0 for j in range(7)])
    for param in range(7):
        J=Mat([*grad,[int(i==param) for i in range(7)]],p)
        if J.rank()==7:break
    else:return
    inv=J.inv(); X=[Poly([a],p) for a in x]; one=Poly([1],p)
    for d in (1,2,3):
        F=[regular([X[j] for j in b],one) for b in blocks]
        F.append(prod(X[j] for j in four)-M)
        target=[-int(f[d]) for f in F]+[int(d==1)]
        step=inv*Mat([[i] for i in target],p)
        for j in range(7):X[j][d]=step[j,0]
    assert all(not regular([X[j] for j in b],one).truncate(4) for b in blocks)
    assert not (prod(X[j] for j in four)-M).truncate(4)
    columns=[]
    for b in four[1:]:
        U=(X[four[0]]*X[b]).truncate(4)
        Ysq=(U*(U+1)*(U+M)).truncate(3)
        c=int(Ysq[0])
        assert c
        # 1/sqrt(1+h) = 1 - h/2 + 3h²/8 to the required order.
        h=Ysq*pow(c,-1,p)-1
        jet=(U.derivative()*(1-h*pow(2,-1,p)+h*h*(3*pow(8,-1,p)))).truncate(3)
        columns.append([int(jet[j]) for j in range(3)])
    W=Mat(columns,p)
    return dict(rank=W.rank(),wronskian=int(W.det()),M=M,parameter=param)


def main():
    rows=json.loads(Path('five_surface_rows.json').read_text())
    points=json.loads(Path('../regconf/five_mark_surface_modular.json').read_text())
    for k,row in rows.items():
        blocks=[b for _,b in row]
        # One residue point per row gives simultaneous bounds on a single
        # characteristic-zero surface germ for every pencil tested there.
        pool=[]
        for pp,x in points[k].items():
            p=int(pp)
            assert all(regular([x[j] for j in b],1)%p==0 for b in blocks)
            assert all(pow((1+a*b)%p,(p-1)//2,p)==1 for a,b in combinations(x,2))
            found={''.join(map(str,f)):v for f in combinations(range(7),4)
                   if (v:=product_fibre(x,blocks,f,p)) is not None}
            score=sum(v['rank'] for v in found.values())
            pool.append((score,p,x,found))
            if score==105:break
        score,p,x,found=max(pool,key=lambda z:z[0])
        print(json.dumps(dict(row=k,prime=p,x=x,certificates=found)),flush=True)


if __name__=='__main__':main()
