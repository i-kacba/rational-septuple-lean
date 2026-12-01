"""Certify product-fibre differentials on the components through rational smooth centres."""
import json
import sys
from fractions import Fraction
from itertools import combinations as choose
from math import prod
from pathlib import Path
from cypari2 import Pari
from flint import nmod_mat as Mat
from five_surface_product import gradient,regular
from five_surface_signs import EDGES

def matrix(par,rows):return par.matrix(len(rows),len(rows[0]),sum(rows,[]))
def lift(y,bs,p,n,slopes):
    mod=p**n;x=[t.numerator*pow(t.denominator,-1,mod)%mod for t in y]
    J=[gradient([t%p for t in x],b) for b in bs]
    for fixed in choose(range(7),2):
        piv=[i for i in range(7) if i not in fixed];H=Mat([[r[i] for i in piv] for r in J],p)
        if H.rank()==5:break
    else:raise ArithmeticError('centre not smooth')
    for j,d in zip(fixed,slopes):x[j]=(x[j]+p*d)%mod
    inv=H.inv();m=p
    while m<mod:
        err=[regular([x[i] for i in b],1) for b in bs];assert all(t%m==0 for t in err)
        v=inv*Mat([[-(t//m)%p] for t in err],p)
        for i,j in enumerate(piv):x[j]=(x[j]+m*int(v[i,0]))%mod
        m*=p
    assert all(regular([x[i] for i in b],1)%mod==0 for b in bs)
    assert all(a%mod for a in x) and len(set(x))==7 and all((1+a*b)%mod for a,b in choose(x,2))
    return x,fixed

def certify(row,bs,par):
    p=row['p'];n=75;centre=list(map(Fraction,row['x'])); slopes=(1,3)
    y,fixed=lift(centre,bs,p,n,slopes); O=par(f'O({p}^{n})'); z=[par(t)+O for t in y];G=[gradient(z,b) for b in bs]
    def nonzero(a):return bool(a!=0)
    t=par('t'); forms={};
    for four in choose(range(7),4):
        M=prod(z[i] for i in four);assert nonzero(M) and nonzero(M-1)
        H=G+[[prod(z[i] for i in four if i!=j) if j in four else 0 for j in range(7)]]
        choices=[]
        for param in fixed:
            J=matrix(par,H+[[int(i==param) for i in range(7)]])
            det=J.matdet()
            if nonzero(det):choices.append((int(det.valuation(p)),param,J))
        if not choices:continue
        ord_det,param,J=min(choices,key=lambda a:a[0]);inv=J**-1;X=z.copy()
        for order in (1,2,3):
            F=[regular([X[i] for i in b],1) for b in bs]+[prod(X[i] for i in four)-M]
            v=inv*par.Col([-f.polcoef(order,t) for f in F]+[int(order==1)])
            X=[x+v[i]*t**order for i,x in enumerate(X)]
        jets=[]
        for b in four[1:]:
            U=X[four[0]]*X[b];u,A,B,C=[U.polcoef(i,t) for i in range(4)]
            S=u*(u+1)*(u+M); D=3*u*u+2*(M+1)*u+M; E=6*u+2*(M+1)
            # Multiply by 8*S^2*sqrt(S); columns use coefficients of 1,t,t^2.
            jets.append([8*S*S*A,16*S*S*B-4*S*D*A*A,24*S*S*C-12*S*D*A*B+(3*D*D-2*S*E)*A**3])
        det=matrix(par,jets).matdet()
        if nonzero(det):rank,h=3,det
        else:
            minors=[j[i]*k[l]-j[l]*k[i] for j,k in choose(jets,2) for i,l in choose(range(3),2)]
            good=[q for q in minors if nonzero(q)]
            if not good:raise ArithmeticError(('rank below two',four))
            rank,h=2,min(good,key=lambda q:int(q.valuation(p)))
        v=int(h.valuation(p));prec=int(h.padicprec(p));assert prec>v
        forms[''.join(map(str,four))]=[rank,param,ord_det,v,prec]
    print(json.dumps(dict(row=row['row'],tag=row['tag'],p=p,N=n,centre=row['x'],fixed=fixed,slopes=slopes,certificates=forms)),flush=True)

if __name__=='__main__':
    rows=json.loads(Path('five_surface_rows.json').read_text());par=Pari();par.allocatemem(48<<20,300<<20,silent=True)
    data=[r for r in map(json.loads,Path('surface-sign-centres.hl.log').read_text().splitlines()) if 'row' in r]
    for row in data[int(sys.argv[1])::3]:certify(row,[b for _,b in rows[row['row']]],par)
