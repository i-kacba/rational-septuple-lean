"""Match Chart I against the shared corpus and solve x=0 on its fixed fibre."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import json

from cypari2 import Pari
import sympy as S

from superpositions_closure import CLOSURES, VALUES, controls, decode_points, equation_data, u, z
from superpositions_genus import fibre, x
from superpositions_kummer import Fpoly
from superpositions_last_edge import pari_poly
from superpositions_weak import pieces, regular, square


def corpus_matches():
    source=Path(__file__).resolve().parents[1]/'boundary_seeds.json'
    seeds=json.loads(source.read_text())
    fibres=defaultdict(set)
    for seed in seeds:
        vals=tuple(map(Fraction,seed['S']))
        assert len(vals)==len(set(vals))==6 and all(vals)
        assert all(square(1+x*y) for x,y in combinations(vals,2))
        B,C=(set(seed[k]) for k in ('Q1','Q2'))
        assert len(B|C)==6 and len(B&C)==2
        assert all(regular(tuple(vals[j] for j in q))==0 for q in (B,C))
        for G,H in ((B,C),(C,B)):
            for (b,e),(a,c),(d,f) in product(permutations(G&H),permutations(G-H),permutations(H-G)):
                chart=tuple(vals[j] for j in (a,b,c,d,e,f))
                a0,b0,c0,d0,e0,f0=chart
                P,Q=a0*d0,b0*c0
                if P*Q==1 or pieces(chart,((0,3),(1,2))):
                    continue
                if any(regular((*chart[:4],v)) for v in (e0,f0)):
                    continue
                fibres[P,Q].add(min(chart,tuple(-v for v in chart)))
    P,Q,*_=controls(0)
    weak=VALUES[0][:-1]
    assert min(weak,tuple(-v for v in weak)) in fibres[P,Q]
    print('corpus rows',len(seeds),'distinct ordered product pairs',len(fibres),
          'labelled matches up to sign',sum(map(len,fibres.values())),flush=True)
    for pair,rows in sorted(fibres.items()):
        for row in sorted(rows):
            print('corpus match',*(str(q) for q in pair),'entries',*(str(v) for v in row),flush=True)


def intersect(f, equation, par, U, Z):
    resultant=f.polresultant(equation,Z)
    assert resultant!=0, 'Unexpected common component'
    result=[]
    for a in par.nfroots(None,resultant):
        if not a:
            continue
        g=par.gcd(f.subst(U,a),equation.subst(U,a))
        if g.poldegree(Z)<=0:
            continue
        result.extend((Fraction(str(a)),Fraction(str(b))) for b in par.nfroots(None,g) if b)
    return int(resultant.poldegree(U)), sorted(set(result))


def fixed_boundary():
    F=Fpoly('I')
    board,R,L,N=equation_data(0)
    e0=-R.nth(0)/R.nth(1)
    w_num=N.nth(1)*R.nth(0)-N.nth(0)*R.nth(1)
    w_den=L.nth(0)*R.nth(1)-L.nth(1)*R.nth(0)
    P,Q,*_=controls(0)
    par=Pari()
    par.default('nbthreads',1)
    par.allocatemem(64*1024**2,256*1024**2,silent=True)
    U=par('boundary_u')
    Z=par.varhigher('boundary_z')
    f=pari_poly(par,U,Z,F)
    core={'a':1,'b':u/z,'c':Q/u,'d':P/z,'e':e0,'f':-board.nth(1)-e0}
    equations={'x=0':w_num}
    equations.update({f'x={label}':w_num-val*w_den for label,val in core.items()})
    equations.update({f'{name}=0':core[name] for name in 'ef'})
    equations.update({f'{a}={b}':core[a]-core[b] for a,b in combinations(core,2)})
    equations.update({'fifth recovery guard':R.nth(1),'seventh recovery guard':w_den})
    for label,equation in equations.items():
        numerator=S.cancel(equation).as_numer_denom()[0]
        degree,points=intersect(f,pari_poly(par,U,Z,numerator),par,U,Z)
        print(label,'resultant degree',degree,'finite nonzero quotient points',points,flush=True)
        for uu,zz in points:
            if not all(square(x) for x in (zz,1+uu,1+P*Q/uu)):
                continue
            print('Square lifts',uu,zz,flush=True)
            list(decode_points(P,Q,CLOSURES[0],uu,zz))


def normalized_boundary():
    """Rational places at the coordinate zeroes and poles of the rooted cover."""
    F=Fpoly('I')
    P,Q,*_=controls(0)
    M=P*Q
    assert set(map(Fraction,S.Poly(F.subs(z,0),u).ground_roots()))=={0,P,Fraction(1331,12340)}
    assert set(map(Fraction,S.Poly(S.Poly(F,z).LC(),u).ground_roots()))=={Q,-M}
    assert (1-M)<0 and not square(1+Fraction(1331,12340))
    counts={}
    for name,place,guard in (('z=0',P,'0'),('z=pole',Q,'pole')):
        rows=[(n,e) for n,e,known,trail in fibre(F,10,place) if known and trail[0]==guard]
        assert all(square(c) for c in (1+place,1+M/place))
        assert rows==([(1,1),(1,1),(2,2)] if place==P else [(1,1),(1,1)])
        counts[name]=4*sum(n//e for n,e in rows)

    for place in (0,'infty'):
        counts[place]=0
        for n,e,known,trail in fibre(F,10,place):
            assert known
            if n!=e:
                assert e==1 and len(trail)==(1 if place==0 else 3)
                continue  # nonrational residue of the normalized quotient place
            if e%2:
                assert place=='infty'
                counts[place]+=2
                continue
            # If h=u or 1/u and y=z or 1/z, the rational coordinate
            # (y-Ah)/h is a uniformizer when the first new exponent is 1/e.
            assert len(trail)>=4 and trail[-2]==f'1/{e}'
            terminal=S.Poly(S.sympify(trail[-1]),x)
            assert terminal.degree()==e and len(terminal.terms())==2
            leading_root_power=Fraction(-terminal.nth(0)/terminal.LC())
            residue=leading_root_power*(M if place==0 else 1)
            if square(residue):
                counts[place]+=4

    assert counts=={'z=0':12,'z=pole':8,0:8,'infty':6}
    print('Rational normalized coordinate boundary places by stratum',counts,flush=True)


if __name__=='__main__':
    corpus_matches()
    normalized_boundary()
    fixed_boundary()
