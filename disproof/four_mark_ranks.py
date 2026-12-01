"""Odd-degree 2-descents for two four-mark quotients, via PARI S-units and local square classes."""
from pathlib import Path
import sys
from itertools import chain
from cypari2 import Pari

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from double_piezas_genus2_rank import local_data, square_in_qp, reduce_mask, span, xor_columns

def rational_class(par, value, prime):
    order = int(par.valuation(value,prime))
    unit = value/par(prime)**order
    if prime == 2:
        r = int(par.lift(par.Mod(unit,8)))
        return order%2 + 2*(r in (3,7)) + 4*(r in (3,5))
    return order%2 + 2*(not par.Mod(unit,prime).issquare())

def descend(par, f, field_poly, rational_root, bad, samples, lower_points):
    x = par('x')
    field,theta = par.polredabs(field_poly,1)
    nf,bnf = par.nfinit(field),par.bnfinit(field,1)
    assert bnf.bnf_get_no()==1 and par.bnfcertify(bnf)
    assert not field_poly.subst(x,theta)
    assert set(int(p) for p in par.factor(abs(f.poldisc()))[0]) | {2} == set(bad)
    scale = f.pollead()
    factors = 1 + int(rational_root is not None)
    all_ideals,places = [],[]
    def kummer(a):
        if rational_root is None:
            return 1,scale*(a-theta)
        if a==rational_root:
            return field_poly.subst(x,a),scale*(a-theta)
        return scale*(a-rational_root),scale*(a-theta)

    for p,sample in zip(bad,samples,strict=True):
        ideals,number_field_class,_ = local_data(par,nf,p)
        all_ideals.extend(ideals)
        def local(v,p=p,number_field_class=number_field_class):
            a,b = v
            if rational_root is None:
                return number_field_class(b)
            return rational_class(par,a,p) + (number_field_class(b)<<3)
        assert all(square_in_qp(par,f.subst(x,a),p) for a in sample)
        basis = span(local(kummer(a)) for a in sample)
        assert len(basis) == len(ideals) + factors-2 + 2*(p==2)
        places.append((p,local,basis))
        print('local',p,'coordinates',sample,'basis',list(basis.values()))
    units = [(1,par.Mod(a,field)) for a in chain(bnf.bnf_get_fu(),[bnf.bnf_get_tu()[1]],par.bnfsunit(bnf,all_ideals)[0])]
    if rational_root is not None:
        units += [(par(u),par.Mod(1,field)) for u in (-1,*bad)]
    def norm_bits(v):
        a,b = v
        n = a*par.norm(b)
        return sum((int(par.valuation(n,p))%2)<<i for i,p in enumerate(bad)) + (int(n<0)<<len(bad))
    conditions = [[norm_bits(v) for v in units]]
    for _,local,basis in places:
        conditions.append([reduce_mask(local(v),basis) for v in units])
    survivors = sum(not any(xor_columns(row,b) for row in conditions) for b in range(1<<len(units)))
    assert survivors==4
    local_two = places[0][1]
    assert all(f.subst(x,a).issquare() for a in lower_points)
    assert len(span(local_two(kummer(a)) for a in lower_points))==2
    print('field',field,'S-units',len(units),'Selmer dimension 2, rational 2-torsion dimension',factors-1)
    return 3-factors

def even_sextic_rank(par,f,bad,samples,local_degrees,partition_at_odd,rank):
    x=par('x')
    # Resolvent of the ten unordered partitions of the roots into two triples.
    # Its roots are the squares of the differences of the complementary triple sums.
    from itertools import combinations
    triples=list(combinations(range(6),3))
    additive=par.matrix(20,20)
    for j,I in enumerate(triples):
        for k,v in enumerate(I):
            for a in range(6):
                coeff=int(a==v+1) if v!=5 else -int(f.polcoef(a))
                J=(*I[:k],a,*I[k+1:])
                if len(set(J))!=3:continue
                sign=(-1)**sum(u>w for i,u in enumerate(J) for w in J[i+1:])
                additive[triples.index(tuple(sorted(J))),j]+=sign*coeff
    additive=2*additive+int(f.polcoef(5))*par.matid(20)
    poly=additive.charpoly(); resolvent=par.Polrev([poly.polcoef(i) for i in range(0,21,2)])
    assert resolvent.subst(x,x*x)==poly and resolvent.poldisc()
    assert {int(l) for l in par.factor(abs(f.poldisc()))[0]}==set(bad)
    field,theta=par.polredabs(f,1); nf=par.nfinit(field); bnf=par.bnfinit(field,1)
    assert bnf.bnf_get_no()==1 and par.bnfcertify(bnf) and not len(par.nfsubfields(f,2))
    local={p:local_data(par,nf,p) for p in bad}
    ideals=[I for ps,_,_ in local.values() for I in ps]
    units=[par.Mod(u,field) for u in [*bnf.bnf_get_fu(),bnf.bnf_get_tu()[1],*par.bnfsunit(bnf,ideals)[0]]]
    def norm_bits(u):
        n=par.norm(u)
        return sum((int(par.valuation(n,p))%2)<<i for i,p in enumerate(bad))+((n<0)<<2)
    rows=[[norm_bits(u) for u in units]]
    for p,sample,degrees in zip(bad,samples,local_degrees,strict=True):
        ideals,vector,scalars=local[p]
        assert sorted(int(g.poldegree()) for g in par.factorpadic(f,p,3)[0])==degrees
        has_partition=any(g.poldegree()==1 for g in par.factorpadic(resolvent,p,3)[0])
        assert has_partition==(partition_at_odd and p!=2)
        assert all(square_in_qp(par,f.subst(x,z),p) for z in sample)
        points=span(reduce_mask(vector(z-theta),scalars) for z in sample)
        # The local theta obstruction gives a kernel of order two for x-T.
        assert len(points)==len(degrees)-1-int(any(d%2 for d in degrees))+2*int(p==2)-int(not has_partition)
        img=span([*points.values(),*scalars.values()]);rows.append([reduce_mask(vector(u),img) for u in units])
    survivors=sum(not any(xor_columns(row,b) for row in rows) for b in range(1<<len(units)))
    assert (len(units),survivors)==((9,32) if rank==3 else (7,8))
    # Eight rational S-unit classes divide the 32 survivors. The real curve
    # has rational points at infinity. Represent divisors relative to infinity+.
    fs=par.factor(f*par.Mod(1,23))[0]; scalars=span([sum((int(h.poldegree())%2)<<i for i,h in enumerate(fs))])
    def image(z):
        assert f.subst(x,z).issquare()
        vals=[(-1)**h.poldegree()*h.subst(x,z) for h in fs];assert all(vals)
        return reduce_mask(sum(int(not v.issquare())<<i for i,v in enumerate(vals)),scalars)
    if rank==3:assert len(span(image(z) for z in [0,-2]))==2
    assert par.polisirreducible(par.hyperellcharpoly(f*par.Mod(1,5)))
    print('Even sextic: fake rank',rank-1,'and nondivisible canonical class; rank',rank)

def main():
    p=Pari()
    p.default('nbthreads',1)
    x=p('x')
    g=x**4+4*x**3-2*x**2+4*x+1
    assert descend(p,(4*x+1)*g,g,p(-1)/4,[2,47],
        [[-150,-148,p(-125)/4],[-149,-148,-106]],[0,p(-1)/4]) == 1
    h=128*x**5+801*x**4+1856*x**3+2080*x**2+1152*x+256
    assert descend(p,h,h,None,[2,3,79],[[-149,-147,-145],[-149],[-150]],[-2,-1])==2
    frob=p.hyperellcharpoly(h*p.Mod(1,5))
    assert frob==x**4+2*x**3+10*x+25 and p.polisirreducible(frob)
    h=-64*x**5-76*x**4-8*x**3+20*x**2+8*x+1
    assert descend(p,h,h,None,[2,3,127],[[-1,p(-1)/2,-79],[-1],[-1]],[-1,p(-1)/2])==2
    assert p.polisirreducible(p.hyperellcharpoly(h*p.Mod(1,5)))
    even_sextic_rank(p,x**6+12*x**4+16*x**3-28*x**2-16*x+16,(2,12457),([-2,-76],[]),([2,4],[2,4]),False,3)
    even_sextic_rank(p,x**6-4*x**5+4*x**4-4*x**3+8*x**2+16*x+4,(2,3),([-76],[]),([6],[3,3]),True,1)
    for quartic,expected in [([0,-4194304,-1195376640,-112487038976,-3476906049536],[0,0,0,-1,1]),
                             ([6400,-288000,4851200,-36249600,101382400],[0,-1,0,-5,6])]:
        a,b,c,d,e=quartic
        I=12*a*e-3*b*d+c*c; J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
        E=p.ellminimalmodel(p.ellinit([0,0,0,-27*I,-27*J]))
        assert list(E[:5])==expected and list(p.ellrank(E)[:2])==[1,1]
        print('0,565,574,586 elliptic projection',expected,'rank 1')
    # The quartic ruling of 1c901df0ff401d45 maps to the last curve.
    for model in ([0,-12,0,32,64],[0,-288,0,16384,0],[0,1,0,1,1],[0,0,0,-4,4]):
        E=p.ellinit(model)
        assert list(p.ellrank(E)[:2])==[1,1]
        print('elliptic',list(p.ellminimalmodel(E)[:5]),'rank 1')

if __name__=='__main__':main()
