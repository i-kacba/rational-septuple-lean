"""Fake 2-descent for y²=−(x²−2x−1)(2x⁴−x²+2x−1), following the 596 certificate."""
from math import gcd
from pathlib import Path
import sys
from cypari2 import Pari

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'regconf'))
from double_piezas_genus2_rank import local_data,span,reduce_mask,square_in_qp,xor_columns


def run():
    par=Pari()
    par.allocatemem(64<<20,256<<20,silent=True)
    x=par('x')
    factors=(x*x-2*x-1,2*x**4-x*x+2*x-1)
    F=-factors[0]*factors[1]
    assert set(map(int,par.factor(abs(F.poldisc()))[0]))=={2,31}
    fields=[]; generators=[]
    for i,f in enumerate(factors):
        K,theta=par.polredabs(f,1)
        nf=par.nfinit(K); bnf=par.bnfinit(K,1)
        assert bnf.bnf_get_no()==1 and par.bnfcertify(bnf)
        assert any(z==x*x-2 for z,_ in par.nfsubfields(K,2))
        assert par.polsturm(K)==2
        ideals=[]; local={}
        for q in (2,31):
            primes,local[q],_=local_data(par,nf,q)
            ideals.extend(primes)
        fields.append((theta,nf,local))
        for a in [*bnf.bnf_get_fu(),bnf.bnf_get_tu()[1],*par.bnfsunit(bnf,ideals)[0]]:
            generators.append([par.Mod(a,K) if j==i else par(1) for j in range(2)])

    def differences(t):
        return [(t-theta)/(-1-theta) for theta,_,_ in fields]

    def real(es):
        return sum(int(v<0)<<(2*j+i) for j,((_,nf,_),a) in enumerate(zip(fields,es))
                   for i,v in enumerate(list(par.nfeltembed(nf,a))[:2]))

    def local(q,es):
        return sum(loc[q](a)<<(16*j) for j,((_,_,loc),a) in enumerate(zip(fields,es)))

    norms=[par.norm(a)*par.norm(b) for a,b in generators]
    conditions=[[int(t<0)+2*(int(par.valuation(t,2))%2)+4*(int(par.valuation(t,31))%2) for t in norms]]
    reals=span([real([par(-1)]*2),*[real(differences(par(i)/8)) for i in range(-48,49)
                                     if F.subst(x,par(i)/8)>0]])
    assert len(reals)==2  # one real component-group generator and the scalar
    conditions.append([reduce_mask(real(a),reals) for a in generators])

    for q,dim,sc,samples in [(2,4,[-1,2,5],[-179,-175,-173]),(31,3,[31,3],[-180,-178,-175])]:
        scalars=span(local(q,[par(n)]*2) for n in sc)
        assert len(scalars)==2
        assert all(square_in_qp(par,F.subst(x,t),q) for t in samples)
        vectors=[local(q,differences(t)) for t in samples]
        if q==2:
            # F mod U=f+gx. For an element h with square norm n=m²,
            # (h+m)²=h*(trace(h)+2m); a nonzero square trace(h)+2m suffices.
            U=x*x-16*x-15
            red=F%U; f,g=red.polcoef(0),red.polcoef(1)
            norm=f*f+16*f*g-15*g*g; trace=2*f+16*g
            assert norm==-147765184 and trace==-40680192
            assert square_in_qp(par,norm,2)
            root=par.sqrt(norm+par('O(2^80)'))
            assert any(t.valuation(2)==4 and (t/(2**4)).lift()%8==1
                       for t in (trace+2*root,trace-2*root))
            # Degree two minus twice the rational basepoint has this class.
            vectors.append(local(q,[U.subst(x,theta) for theta,_,_ in fields]))
        image=span([*scalars.values(),*vectors])
        assert len(image)-len(scalars)==dim
        conditions.append([reduce_mask(local(q,a),image) for a in generators])
        print('local',q,'image mod scalars',dim,'generators',samples, '+ U' if q==2 else '')

    survivors=sum(not any(xor_columns(row,m) for row in conditions)
                  for m in range(1<<len(generators)))
    assert len(generators)==13 and survivors==16
    # Of the rational scalars −1,2,31, exactly 2 is a square in both
    # fields: the first field is precisely Q(sqrt(2)).
    orders=[int(par.hyperellcharpoly(F*par.Mod(1,q)).subst(x,1)) for q in (3,5,7,13)]
    assert orders==[24,60,32,194] and gcd(*orders)==2
    assert set((int(a),int(b)) for a,b in par.hyperellratpoints(F,100000))=={(i,j) for i in (-1,1) for j in (-2,2)}
    charpoly=par.hyperellcharpoly(F*par.Mod(1,13))
    assert par.polisirreducible(charpoly)
    print('candidates',survivors,'scalar image',4,'rank upper bound',1,'torsion order',2)
    print('Jacobian orders',orders,'simple Frobenius at 13',charpoly)


if __name__=='__main__':run()
