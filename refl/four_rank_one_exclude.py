"""Eliminate the original three R5 marks on each elliptic projection, including exceptional fibres."""
import json
from fractions import Fraction
from cypari2 import Pari
from flint import fmpq_poly
from four_height import R, fmpq_mpoly, ratroots, root
from four_decode import fl
from four_rank_one_lifts import ROWS
from four_low_queue import ROOT
from four_piezas_plane import tuples

def run(row,ident):
    p=Pari()
    p.allocatemem(64<<20,512<<20,silent=True)
    u,V,k=map(p,['x','y','z'])
    r=p.varlower('ellr',k)
    d=ROOT/row
    model=json.loads((d/'model.json').read_text())
    F=fmpq_mpoly(model['forms'][ident],R)
    plane=p(str(F).replace('k','z').replace('r','t')).subst('t',r)
    exceptional=set()
    def roots(poly):
        if poly.poldegree(r)>0:
            nums=[poly.polcoef(i,r) for i in range(int(poly.poldegree(r))+1)]
            assert all(v.type() in ('t_INT','t_FRAC') for v in nums),[(v.type(),str(v)[:90]) for v in nums[:2]]
            exceptional.update(ratroots(fmpq_poly([fl(Fraction(str(v))) for v in nums])))
    roots(plane.pollead(k))
    K=p.Mod(k,plane/plane.pollead(k))
    def invert(val):
        assert val
        # A nonzero field element is evaluated as a polynomial of degree <2 in k.
        # Its norm records its zeros over both sheets.
        val=K**0*val
        norm=val.norm()
        roots(norm.numerator());roots(norm.denominator())
        return 1/val
    a,b=r*r-1,(2*r-1)/(r-1)**2
    m=a*b
    invert(K);invert(1-m)
    entries={0:u,3:V,4:a,5:V*K,6:b*invert(K)}
    def elementary(es,values):
        for val in values:es=[q+t*val for q,t in zip(es+[0],[0]+es)]
        return es
    e0,e1,e2,e3,e4=elementary([1],[entries[j] for j in (3,4,5,6)])
    A=(V**2-e4)**2
    B=2*(V**2-e4)*V**2*e1-4*V**3*(V*e1+e3)
    C=(V**2*e1)**2-4*V**3*(V**2+V*e2+e4)
    ef=[1,-B/A,C/A] # the two distinct scaled Piezas fifths
    eqs=[]
    for block in tuples(tuple(map(int,row.split(','))))[1]:
        assert {1,2}<=set(block) and 7 not in block
        _,e1,e2,e3,e4,e5=elementary(ef,[entries[j] for j in block if j not in (1,2)])
        Q=(V**2*e1-e5)**2-4*V**3*(V**2+V*e2+e4)
        eqs.append(Q)
    # This ordering of the blocks is part of the certificate.
    Q,S,W=eqs
    assert Q.subst(u,a)==W and W.poldegree(u)<=0
    # The spare differs from x4 on the ordinary locus.
    L=(Q-W)/(u-a)
    assert L.poldegree(u)==1
    conditions=[W,p.polresultant(L,S,u)]
    reduced=[]
    for item in conditions:
        if not item:continue
        val=item.valuation(V)
        item=item/V**val # V=x3^2 is nonzero
        assert item.denominator().poldegree(V)==0
        reduced.append(item)
    g=0
    for item in sorted(reduced,key=lambda q:q.poldegree(V)):
        v=item
        while v:
            # Monic Euclidean division works after specialization except
            # at zeros/poles of each coefficient used as a divisor.
            v*=invert(v.pollead(V))
            g,v=v,g%v if g else 0
        if g.poldegree(V)==0:break
    print(row,'generic gcd',g.poldegree(V),'exceptional',sorted(exceptional),flush=True)
    assert g==1
    rejected=[]
    for rr in sorted(exceptional|{Fraction(1),Fraction(-1),Fraction(0),Fraction(1,2)}):
        if rr in (0,-1,1,Fraction(1,2)):
            rejected.append([str(rr),'chart guard']);continue
        g0=F.subs({'r':fl(rr)})
        ks=ratroots(fmpq_poly([g0.to_dict().get((i,0),0) for i in range(int(F.degrees()[0])+1)]))
        for kk in ks:
            if kk in (0,1):continue
            pp,qq=rr**2-1,(2*rr-1)/(rr-1)**2
            if pp*kk==qq:continue
            assert not root(1+pp*kk) or not root(1+qq/kk),(rr,kk)
        rejected.append([str(rr),list(map(str,ks))])
    (d/'rank_one_exclusion.json').write_text(json.dumps(dict(gcd='1',rational_specializations=rejected,excluded=True),indent=2))
def swapped(row,ident):
    from four_piezas_plane import ALL_MARKS
    from superpositions import transform
    perm=(0,1,2,5,6,3,4)
    marks={ALL_MARKS[i] for i in map(int,row.split(','))}
    assert {transform(v,perm) for v in marks}==marks
    d=ROOT/row
    m=json.loads((d/'model.json').read_text())
    k,r=R.gens()
    F=fmpq_mpoly(m['forms'][ident],R)
    exceptions=set()
    for s in [*m['forms'].values(), *m['removed_plane_guards']]:
        g=fmpq_mpoly(s,R)
        n,l=g.degrees()
        # Swap the two matching pairs: (k,r) -> (1/k,r/(r-1)).
        pull=sum(c*k**(n-i)*r**j*(r-1)**(l-j) for (i,j),c in g.to_dict().items())
        res=F.resultant(pull,'k')
        assert res
        coeffs=res.to_dict()
        exceptions.update(ratroots(fmpq_poly([coeffs.get((0,j),0) for j in range(res.degrees()[1]+1)])))
    assert exceptions=={-1,0,Fraction(1,2),1}
    (d/'rank_one_exclusion.json').write_text(json.dumps(dict(permutation=perm,
        rational_specializations=[[str(v),'chart guard'] for v in sorted(exceptions)],excluded=True),indent=2))
    print(row,'pair swap',sorted(exceptions),flush=True)

if __name__=='__main__':
    import sys
    for i in map(int,sys.argv[1:] or [0,1]):(run,swapped)[i](*ROWS[i][:2])
