"""Recover scale and test all three original spare equations over Q(E)."""
import json
from cypari2 import Pari
from four_rank_one_lifts import ROWS
from four_low_queue import ROOT
from four_piezas_plane import tuples

def run(row,ident):
    p=Pari()
    p.allocatemem(48<<20,512<<20,silent=True)
    u,k,r=map(p,['x','y','z'])
    d=ROOT/row
    def parse(s):return p(s.replace('k','y').replace('r','z'))
    curve=parse(json.loads((d/'model.json').read_text())['forms'][ident])
    k=p.Mod(k,curve/curve.pollead(k))
    G=json.loads((d/'rank_one_h.json').read_text())
    assert G[1:] == ['0','1']
    H=-parse(G[0]).subst('y',k)
    a=r**2-1;b=(2*r-1)/(r-1)**2;m=a*b
    T=(k+b)*(1+a*k)
    V=(T*m-H)/(H-T)/k
    v=k*V
    mean=((1+m+2*b)*(V+a)+(1+m+2*a)*(v+b/k))/(1-m)**2
    diff2=H*((1+v)/(k*(m-1)))**2
    other={3:V,4:a,5:v,6:b/k,0:u}
    blocks=tuples(tuple(map(int,row.split(','))))[1]
    eqs=[]
    for block in blocks:
        assert {1,2}<=set(block) and 7 not in block
        es=[1,2*mean,mean**2-diff2]
        for j in block:
            if j in (1,2):continue
            val=other[j]
            es=[q+t*val for q,t in zip(es+[0],[0]+es)]
        _,e1,e2,e3,e4,e5=es
        eqs.append((V**2*e1+(-e5))**2-4*V**3*(V**2+V*e2+e4))
    g=p(0)
    for eq in eqs:g=p.gcd(g,eq)
    if g:g/=g.pollead(u)
    out={}
    for name,val in [('H',H),('V',V),('B',1+b/k),('H*V',H*V),('H/B',H/(1+b/k)),('V/B',V/(1+b/k))]:
        out[name]=dict(function=str(val.lift()).replace('y','k').replace('z','r'),norm=str(p.factor(val.norm())).replace('z','r'))
    out.update(spare_gcd=[str(g.polcoef(i,u).lift()).replace('y','k').replace('z','r') for i in range(int(g.poldegree(u))+1)] if g else None)
    print(row,'spare degree',g.poldegree(u),'norms',[(j,z['norm']) for j,z in out.items() if isinstance(z,dict)],flush=True)
    (d/'rank_one_cover.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':
    for row,i,*_ in ROWS:run(row,i)
