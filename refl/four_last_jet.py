"""Direct characteristic-zero Hensel proof for the last two rows in the seven original entries."""
import sys
import json
from itertools import combinations
from math import prod
from pathlib import Path
from four_last_places import P,t,R,K,Y,fmpq_mpoly,move,branches,local,Polynomial,lift
from four_dyadic_model import terms,equations
from four_piezas_plane import tuples

def physical_series(key,precision):
    data=json.loads(Path("four_last_places_"+key+".json").read_text())["Q"]
    model=next(r for r in json.loads(Path("four_last_"+key+".json").read_text()) if r["id"]==data["factor"])
    assert data["k0"]=="0" and data["r0"]=="None" and not data["swap"]
    f=move(fmpq_mpoly(model["F"],R),0,None);target=tuple(map(tuple,data["steps"]))
    reg,steps=next((z,s) for z,s in branches(f) if s==target)
    k,r=local(reg,steps,0,None,precision,False)
    nd=json.loads(Path("four_last_map_"+data["factor"]+".json").read_text())
    h=Polynomial(nd["N"])(k,r)/Polynomial(nd["D"])(k,r)
    row=tuple(map(int,key.split(",")))
    return lift(k,r,h,data["choice"],tuples(row)[1],coordinates=True)

def ord_t(z):
    if z.type()=="t_SER":
        return int(z.valuation(t))
    return int(z.valuation(t)) if z else 10000

def certify(row,w,co):
    L=len(co[0]);assert all(len(a)==L and P(a[0]) for a in co)
    err=P(f"O(t^{L})");u=[P.Polrev(list(map(P,a)),t)+err for a in co]
    vals=[];mat=[]
    for eq in equations(row):
        terms_t=[(sum(a*b for a,b in zip(w,ex)),ex,c) for ex,c in terms(eq)]
        shift=min(d for d,_,_ in terms_t)
        f=P(0);g=[P(0)]*7
        for d,ex,c in terms_t:
            m=t**(d-shift)*c*prod(v**i for v,i in zip(u,ex) if i);f+=m
            for i,e in enumerate(ex):
                if e:g[i]+=e*m/u[i]
        vals.append(f);mat.append(g)
    n=min([L,*map(ord_t,vals)]);e=0;cols=list(range(7))
    for j in range(6):
        order,i,k=min((ord_t(mat[i][k]),i,k) for i in range(j,6) for k in range(j,7))
        if not mat[i][k]:return
        e=max(e,order)
        mat[i],mat[j]=mat[j],mat[i]
        for r in mat:r[k],r[j]=r[j],r[k]
        cols[k],cols[j]=cols[j],cols[k]
        for i in range(j+1,6):
            a=mat[i][j]/mat[j][j]
            assert ord_t(a)>=0
            mat[i]=[b-a*c for b,c in zip(mat[i],mat[j])]
    if n<=2*e:return
    # Every pivot is known exactly in valuation, so the selected inverse has
    # pole order at most e (integral Gaussian eliminations in the valuation ring).
    x=[t**a*b for a,b in zip(w,u)];h=n-e
    for i,j in combinations(range(7),2):
        f=x[i]-x[j]
        if not f or ord_t(f)>=min(w[i],w[j])+h:return
    M=prod(x[i] for i in (3,4,5,6))-1
    if not M or ord_t(M)>=sum(w[i] for i in (3,4,5,6))+h:return
    edges=[]
    for i,j in combinations(range(7),2):
        f=1+x[i]*x[j];d=ord_t(f)
        if not f or d>=w[i]+w[j]+h or d%2:return
        c=f.polcoef(d,t)
        if not c.issquare():return
        edges.append([d,str(c)])
    return dict(n=n,e=e,pivot_columns=cols[:6],edges=edges)

def main():
    dst=Path("four_last_jets.json")
    if "--replay" in sys.argv:
        rows=json.loads(dst.read_text())
        for key,z in rows.items():
            assert certify(tuple(map(int,key.split(","))),z["w"],z["units"])==z["proof"]
        print("replayed",len(rows),"seven-coordinate characteristic-zero Hensel jets")
        return
    rows={}
    for key in ["0,565,586,606","0,564,601,606"]:
        row=tuple(map(int,key.split(",")))
        for precision in (64,96,144):
            x=physical_series(key,precision);w=list(map(ord_t,x))
            scale=[a/t**j for a,j in zip(x,w)]
            for L in (6,8,12,16,24,32,48,64):
                if min(a.serprec(t) for a in scale)<L:break
                co=[[str(a.polcoef(i,t)) for i in range(L)] for a in scale]
                proof=certify(row,w,co)
                if proof:
                    rows[key]=dict(w=w,units=co,proof=proof)
                    print(key,"w",w,"precision",L,"residual",proof["n"],"inverse bound",proof["e"],flush=True)
                    dst.write_text(json.dumps(rows,indent=1));break
            if key in rows:break
        assert key in rows

if __name__=="__main__":main()
