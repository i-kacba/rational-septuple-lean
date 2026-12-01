"""Exact projection, canonical model and exceptional fibres of the compact 581 genus-two factors."""
import ast
import re
import json
import sys
import flint
import sympy as S
from mirror_planes import ROOT, Pari
sys.path.insert(0,str(ROOT/'regconf'))
from double_piezas_genus2 import adjoints,u,z


def extract(key):
    data=json.loads((ROOT/'regconf'/f'mirror_{key}.json').read_text())
    ctx=flint.fmpz_mpoly_ctx.get((*data['projection'],data['middle_variable']))
    factors=[[h for h,m in flint.fmpz_mpoly(t,ctx).factor()[1] if h.degrees()[2]>0] for t in data['resultant_of']]
    curves=set()
    for f in factors[0]:
        for g in factors[1]:
            if min(f.degrees()[2],g.degrees()[2])>2:continue
            for h,m in f.resultant(g,2).factor()[1]:
                if h.degrees()[:2]==(8,16):
                    curves.add(str(h))
    assert len(curves)==1
    return curves.pop()


def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True)
    F=extract('581_601_614')
    assert F==extract('581_602_615')
    V=p('v');R=p.varlower('compact_r')
    G=p(F).subst('L',R*V)/V**8
    print('plane',G,flush=True)
    D,E=adjoints(p,G,R,V)
    K=S.Symbol('k')
    A=2*K*K*(K*K+1);B=2*K*K*(K*K+2*K-1);C=(K*K-1)*(3*K*K-1)
    target=A*A*u*u-B*B*u+C*C
    g=S.sympify(str(G),locals={str(R):u,str(V):z})
    numerator=S.factor(E-3*D); denominator=S.factor(4*D)
    numerator,denominator=S.fraction(S.cancel(numerator/denominator))
    # Bind the Lean plane and two rational functions to the exact source eliminant.
    lean=(ROOT/'lean'/'Disproof'/'Mirror581Plane.lean').read_text()
    for name,value in [('plane',g),('numerator',numerator),('denominator',denominator)]:
        m=re.search(r'def '+name+r' := matrix (\[.*?\])\n\n',lean,re.S)
        rows=ast.literal_eval(m[1])
        decoded=sum(c*u**i*z**j for j,row in enumerate(rows) for i,c in enumerate(row))
        assert S.expand(decoded-value)==0
    print('canonical k', numerator,denominator,flush=True)
    res=S.resultant(g,numerator-K*denominator,z)
    mixed=[h for h,j in S.factor_list(res)[1] if h.has(u) and h.has(K)]
    assert len(mixed)==1 and S.cancel(mixed[0]/target).is_Rational
    cert=S.factor(S.gcd(S.resultant(numerator,denominator,z),S.resultant(g,denominator,z)))
    print('basepoint eliminant',cert,flush=True)
    for (r,m) in S.polys.polytools.ground_roots(cert,u).items():
        h=S.gcd(S.gcd(g.subs(u,r),numerator.subs(u,r)),denominator.subs(u,r))
        print('base',r,S.factor(h),S.polys.polytools.ground_roots(h,z),flush=True)
    for a in (0,1):
        print('guard ordinate at r',a,S.factor(g.subs(u,a)),flush=True)

if __name__=='__main__':main()
