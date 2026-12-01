"""Rebuild the distinct-spare plane for 0,596,599,610 from its three regular fifth equations."""
from fractions import Fraction
from pathlib import Path
import json

from cypari2 import Pari
from flint import fmpz_mpoly, fmpz_mpoly_ctx
from four_piezas_plane import tuples

ROOT = Path(__file__).resolve().parents[1]
ROW = '0,596,599,610'
TAG = '81dd3d98e9afb94d'


def elementary(coefficients, values):
    for x in values:
        coefficients = [a+x*b for a,b in zip(coefficients+[0],[0]+coefficients)]
    return coefficients


def equations():
    ring = fmpz_mpoly_ctx.get(('u','V','k','r'))
    u,V,k,r = ring.gens()
    a = r*r-1
    M = k*(r-1)**2
    D = V*M**2
    entries = {0:u*M, 3:V*M, 4:a*M, 5:k*V*M, 6:2*r-1}
    guards = (V,k,r,r+1,r-1,2*r-1,r*r-r+1)

    def strip(f):
        assert f
        for g in guards:
            while not f%g:
                f //= g
        return f // f.content()

    _,e1,e2,e3,e4 = elementary([1],[entries[j] for j in (3,4,5,6)])
    A = (D**2-e4)**2
    B = 2*(D**2-e4)*D**2*e1 - 4*D**3*(D*e1+e3)
    C = (D**2*e1)**2 - 4*D**3*(D**2+D*e2+e4)
    common = A.gcd(B).gcd(C)
    assert strip(common).is_constant()
    siblings = [A//common,-B//common,C//common]
    blocks = tuples(tuple(map(int,ROW.split(','))))[1]
    equations = []
    for block in blocks:
        assert {1,2}<=set(block) and 7 not in block
        e0,e1,e2,e3,e4,e5 = elementary(siblings,[entries[j] for j in block if j not in (1,2)])
        equations.append((D**2*e1-e5)**2-4*D**3*e0*(D**2*e0+D*e2+e4))
    return equations,strip


def plane():
    (Q,S,W),strip = equations()
    u,V,k,r = W.context().gens()
    a = r*r-1
    assert W.degrees()[0]==0 and Q.compose(a,V,k,r)==W and not (Q-W)%(u-a)
    L = strip((Q-W)//(u-a))
    assert L.degrees()[0]==1
    elim_u = strip(L.resultant(strip(S),'u'))
    return strip(W),elim_u


def main():
    W,H = plane()
    print('distinct-spare equations',W.degrees(),H.degrees(),flush=True)
    whole = W.resultant(H,'V')
    assert whole
    ring = fmpz_mpoly_ctx.get(('k','r'))
    projected = ring.from_dict({(k,r):c for (_,_,k,r),c in whole.to_dict().items()})
    forms = json.loads((ROOT/'refl/four_low_batch'/ROW/'model.json').read_text())['forms']
    source = fmpz_mpoly(forms[TAG],ring)
    pari = Pari()
    pari.default('nbthreads',1)
    pari.allocatemem(128<<20,512<<20,silent=True)
    k,r = map(pari,('k','r'))
    F = pari(str(source))
    fibres = set()
    pairs = set()
    for factor,_ in projected.factor()[1]:
        h = source.resultant(factor,'k')
        assert h
        roots = pari.nfroots(None, pari.Polrev([int(h[0,i]) for i in range(h.degrees()[1]+1)]))
        for t in roots:
            q = Fraction(str(t))
            fibres.add(q)
            if q in (0,-1,1,Fraction(1,2)):
                continue
            gcd = pari.gcd(F.subst(r,t),pari(str(factor)).subst(r,t))
            assert gcd
            pairs.update((q,Fraction(str(s))) for s in pari.nfroots(None,gcd))
    print('rational r:',sorted(fibres),'other pairs:',sorted(pairs),flush=True)
    assert fibres == {-1,0,Fraction(1,2),1,Fraction(4,3),2,3}
    assert pairs == {(Fraction(4,3),Fraction(-5,7)), (3,0)}
    for t,u in pairs:
        assert not u or 1+(2*t-1)/((t-1)**2*u)==-20
    return fibres,pairs


if __name__=='__main__':
    main()
