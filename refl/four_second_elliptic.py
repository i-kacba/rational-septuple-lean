"""Identify the diagonal quotient and enumerate its Mordell--Weil combinations exactly."""
import json
from pathlib import Path
from four_torsion_cover import pari as P,x,y,equation,radicand,inverse_invariant,multiplier,evaluate_in_field

def main():
    X=P.Mod(x,equation)
    u,qp=inverse_invariant()
    xx,yy=-8*X/y,64/y
    assert evaluate_in_field(u,xx,yy)==u/qp
    assert xx**3-3*xx*yy-yy*(yy-8)==0
    # U = x(P + (0,0)); the diagonal gives P -> (0,0)-P.
    U=8*y/X**2
    assert 8*yy/xx**2==U
    scale=8*y/X**3
    assert radicand(U)==scale**2*radicand(X)
    assert (8*yy/xx**3)*multiplier(X,y)/(qp*multiplier(xx,yy))==scale
    E=P.ellinit([0,-15,0,-384,4096])
    rank=E.ellrank();tors=E.elltors()
    assert rank[0]==rank[1]==1 and tors[0]==3
    G=P([8,24]);T=P([32,96]);assert E.ellorder(T)==3 and E.ellorder(G)==0
    assert E.elladd(G,T)==rank[3][0]
    assert E.ellsaturation([G],101)==[G]
    Emin,change=E.ellminimalmodel()
    assert list(Emin[:5])==[1,-1,1,-29,37]
    assert P.ellchangepoint(G,change)==[1,2] and P.ellchangepoint(T,change)==[7,8]
    lifts=[]
    for i in range(-24,25):
        for j in range(3):
            pt=E.elladd(E.ellmul(G,i),E.ellmul(T,j))
            if len(pt)==1:fits=True
            else:
                z=pt[0]/4
                fits=(4*z**3+(3*z-8)**2).issquare()
                assert bool(fits)==(z in (0,-4,2,8))
            if fits:lifts.append(dict(multiple=i,torsion=j,point=str(pt)))
    assert len(lifts)==9
    data=dict(curve="Y^2=X^3-15X^2-384X+4096",cremona="486f1",rank=str(rank),torsion=str(tors),
              minimal_generator=[1,2],generator=[8,24],torsion_generator=[32,96],
              saturation_prime_bound=101,combinations=147,rational_fibres=lifts,
              source="https://github.com/JohnCremona/ecdata/blob/master/allgens/allgens.00000-09999")
    Path("four_second_elliptic.json").write_text(json.dumps(data,indent=1))
    print("486f1, rank 1, torsion 3, 147 combinations, 9 split fibres, all 18 lifts boundary")

if __name__=="__main__":main()
