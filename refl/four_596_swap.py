"""Identify the second genus-four cover with the classified shared-596 quartic."""
import json,sys
from fractions import Fraction
from pathlib import Path
import sympy as S
from cypari2 import Pari
from four_height import root
from four_low_lifts import decode
from four_piezas_plane import make,make_chart
from four_swap import quotient

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"regconf"))
from double_piezas_genus2 import adjoints,u,z
from double_piezas_genus2_rank import rank_certificate

DIR=Path("four_low_batch/0,576,578,596")
KEY="7f50c6f961db02eb"
def read(name):return json.loads((DIR/name).read_text())
def rational_roots(poly,var):
    assert poly!=0
    return set(S.polys.polytools.ground_roots(poly,var))

def main():
    p=Pari();p.allocatemem(64<<20,256<<20,silent=True);p.default("nbthreads",1)
    orig=read("model.json")["forms"][KEY]
    plane=quotient(orig);assert plane==read("swap_quotient.json")["quotient"]
    v=p("v");b=p.varlower("orig")
    D,E=adjoints(p,p(plane.replace("k","v").replace("r","t")).subst("t",b),b,v)
    F=S.sympify(plane,locals={"r":u,"k":z})
    x,y,U,t=S.symbols("x y U t")
    H=4*x**6-2*x**4+2*x**3+7*x**2+4*x+1
    N=20*x**4-4*x**3+27*x**2+18*x+7
    A=5*x**2-6*x+5
    assert S.discriminant(A,x)<0
    # x = 1+3E/D, u=(N+(2-10x)*y)/A. Elimination gives this relation.
    relation=S.factor((A*u-N)**2-(2-10*x)**2*H)
    res=S.factor_list(S.resultant(F,3*E+(1-x)*D,z))[1]
    mixed=[f for f,e in res if f.has(x) and f.has(u)];assert len(mixed)==1
    relprim=[f for f,e in S.factor_list(relation)[1] if f.has(u)]
    assert len(relprim)==1 and S.cancel(relprim[0]/mixed[0]).is_Rational
    # Direct substitution also holds when an extraneous resultant factor vanishes.
    # This identity covers every affine D!=0 point including singular specializations.
    poly=S.Poly(mixed[0],x)
    pull=sum(a*(D+3*E)**i*D**(poly.degree()-i) for (i,),a in poly.terms())
    assert S.rem(pull,F,z)==0
    Q=lambda a,b=1:S.Rational(a,b)
    T=2*(x-1)/(x+1);f=t**6+8*t**5+56*t**4+192*t**3+336*t**2-128*t+256
    assert S.factor(f.subs(t,T)*(x+1)**6-1024*H)==0
    xx=p("x")
    rank_certificate(p,p(str(f).replace("**","^")).subst("t",xx))
    print("Jacobian rank 2, trivial rational torsion",flush=True)
    hh=p(str(H).replace("**","^"))
    height=1000000
    finite=sorted((Fraction(str(a)),Fraction(str(c))) for a,c in p.hyperellratpoints(hh,height))
    assert len(finite)==12
    print("hyperellratpoints",height,finite,"two points at infinity",flush=True)
    def modH(e):
        a,b=S.fraction(S.cancel(e))
        assert not b.has(y)
        return S.factor(S.rem(a,y*y-H,y)/b)
    V=(N+(2-10*x)*y)/A
    R=(4*x**4-4*x**3-x*x+2*x+3-(2*x-2)*y)/4
    L=(4*x**3-x-2*y-1)/2
    assert modH(V*R-L**2)==0
    B=(t-2)**4*U**2-4*(t**4+4*t**3+22*t**2-8*t+8)*U+16*(t**2+1)
    assert modH(B.subs({U:R,t:T}))==0
    # A finite rational point with u=(1-2/r)^2 !=0 gives rational sqrt(R).
    # B excludes R=0 at finite rational t. Disproof's paired-divisor classification
    # restricts nonzero t to -4,-2,6/5. Include t=0 and all chart/pole cases.
    t_values=[-4,-2,Q(6,5),0]
    x_values={S.solve(2*(x-1)-t0*(x+1),x)[0] for t0 in t_values}|{-1,Q(1,5)}
    allowed={Q(0)};base={}
    for name,G in [("D=0",D),*[(str(a),3*E+(1-a)*D) for a in sorted(x_values)]]:
        roots=rational_roots(S.resultant(F,G,z),u)
        base[name]=sorted(map(str,roots));allowed.update(roots)
    # The smooth source has function field Q(x,y)(sqrt(V)). At every finite
    # rational x the norm of V is nonzero and both V and its conjugate are finite.
    norm=S.factor(modH(V*V.subs(y,-y)))
    assert S.factor(norm-(16*x*x+11*x+3)**2/A)==0
    assert S.discriminant(16*x*x+11*x+3,x)<0
    # At the two rational infinities y/x^3 tends to +/-2. The negative
    # branch has V/x^2 -> 8. The norm then gives V -> 32/5 on the positive branch.
    big=S.limit(V.subs(y,-2*x**3)/x**2,x,S.oo)
    small=S.limit(norm/(big*x**2),x,S.oo)
    assert big==8 and small==Q(32,5) and root(Fraction(big)) is None and root(Fraction(small)) is None
    normal=[]
    for a in sorted(x_values):
        sy=root(Fraction(H.subs(x,a)))
        if sy is None:continue
        for c in sorted({sy,-sy}):
            value=Fraction(V.subs({x:a,y:c}));sv=root(value)
            if sv is not None:
                assert value
                for v0 in (sv,-sv):normal.append([str(a),str(c),str(v0)])
    assert len(normal)==14
    k,r=S.symbols("k r");direct=S.sympify(orig)
    exceptional_k=rational_roots(direct.subs(k,-1),r)
    assert exceptional_k=={0}
    square={a for a in allowed if root(Fraction(a)) is not None}
    assert square=={0,1,4,9,25}
    rvals={Q(2,1-sign*S.sqrt(a)) for a in square for sign in (-1,1) if 1-sign*S.sqrt(a)!=0}
    row=(0,576,578,596);_,X,den=make_chart();chart=(*make(row,X,den),X,den)
    fibres={};lifts=[]
    for a in sorted(rvals):
        kvals=rational_roots(direct.subs(r,a),k);fibres[str(a)]=sorted(map(str,kvals))
        if a in (0,-1,1,Q(1,2)):continue
        for c in kvals:
            if c in (0,1):continue
            pp=a*a-1;qq=(2*a-1)/(a-1)**2
            out=decode(row,Fraction(a),Fraction(c),chart)
            assert pp*c==qq and not any(l.get("ordinary") for l in out)
            lifts.append(dict(r=str(a),k=str(c),guard="x4=x6 since p*k=q",h=out))
    assert len(lifts)==2
    result=dict(factor=KEY,D=str(D),E=str(E),canonical="x=1+3*E/D",curve=str(H),
                u=str(V),shared_t=str(T),shared_R=str(R),square_root_uR=str(L),
                rank=2,torsion=1,abscissa_height=height,finite_points=[[str(a),str(c)] for a,c in finite],
                infinity_points=2,source_normalization_points=normal,source_infinity_tests=[str(big),str(small)],exceptional_u=base,square_u=sorted(map(int,square)),
                chart_fibres=fibres,residual_pairs=lifts,ordinary=0)
    (DIR/"shared_596.json").write_text(json.dumps(result,indent=1))
    print("all rational points on the genus-four normalization",normal,flush=True)
    print("all-height square u",sorted(square),"r fibres",fibres,"residual pairs",lifts,flush=True)

if __name__=="__main__":main()

