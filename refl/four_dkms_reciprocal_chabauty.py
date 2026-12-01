"""A shared genus-two quotient excludes two reciprocal genus-three DKMS factors."""
import json
from fractions import Fraction
from cypari2 import Pari
from four_dkms_class_rank import local_data, qclass, reduce_mask, span, square_in_qp
from four_dkms_class_chabauty import Jacobian
from four_expensive_dkms_search import ROOT, R, fmpq_mpoly, mp_roots, decode, root
from four_low_queue import join

ROWS={'315,561,576,578':('99920af22e582fad',1), '315,561,576,577':('f14f9d4ae8d4d8dd',-1)}
MODEL='x^5+17*x^4-16*x^3+224*x^2+512*x+256'
SAMPLES={2:(-1,-349,-344),47:(-1,-349,-348)}

def rank_bound():
    p=Pari();x=p('x');f=p(MODEL);g=f/(x+1);K,theta=p.polredabs(g,1)
    assert not g.subst(x,theta) and f.pollead()==1
    assert set(map(int,p.factor(abs(f.poldisc()))[0]))==set(SAMPLES)
    nf,bnf=p.nfinit(K),p.bnfinit(K,1)
    assert bnf.bnf_get_no()==1 and p.bnfcertify(bnf)
    local={l:local_data(p,nf,l) for l in SAMPLES}
    ideals=[I for parts in local.values() for I in parts[0]]
    units=[(p(1),p.Mod(z,K)) for z in [*bnf.bnf_get_fu(),bnf.bnf_get_tu()[1],*p.bnfsunit(bnf,ideals)[0]]]
    units.extend((p(z),p.Mod(1,K)) for z in (-1,*SAMPLES))
    def norm_bits(pair):
        a,b=pair;n=a*p.norm(b)
        return sum((int(p.valuation(n,l))%2)<<i for i,l in enumerate(SAMPLES))|(int(n<0)<<2)
    columns=[norm_bits(v) for v in units];shift=3;data={}
    for l,(ideals,field_class,_) in local.items():
        def coord(v):return qclass(p,v[0],l)|(field_class(v[1])<<3)
        points=list(map(p,SAMPLES[l]));samples=[]
        for z in points:
            assert not f.subst(x,z) or square_in_qp(p,f.subst(x,z),l)
            samples.append(coord((g.subst(x,z) if z==-1 else z+1,z-theta)))
        basis=span(samples);required=len(ideals)+2*(l==2)
        assert len(basis)==required
        for j,v in enumerate(units):
            mask=reduce_mask(coord(v),basis);assert mask.bit_length()<=18
            columns[j]|=mask<<shift
        shift+=18;data[l]=dict(samples=list(SAMPLES[l]),basis=list(basis.values()),dimension=required)
    rank=len(columns)-len(span(columns))-1  # two rational factors give one rational 2-torsion dimension
    assert rank==1
    return dict(model=MODEL,field=str(K),class_number=1,S_units=[[str(a),str(b)] for a,b in units],
                constraints=columns,local=data,rank_upper=rank)

class QuotientJacobian(Jacobian):
    def __init__(self,l=None):
        self.par=p=Pari();self.p=l;self.x=x=p('x');self.e=e=p.Mod(1,l) if l else p(1)
        self.F=self.g=e*p(MODEL);self.zero=p.Pol([e],x),p.Pol([e*0],x)
        self.G=(e*x,16*e)

def disks():
    # Translate ord(G mod 5)*G by [(0,16)+(-1,0)-2 infinity].
    # At (0,16) use z as uniformizer; at (-1,0) use v; dz/(2v)=dv/F'(z).
    prime=5;order=QuotientJacobian(prime).order();J=QuotientJacobian();x=J.x
    step=J.mul(J.G,order);assert step!=J.zero
    u,v=J.add(J.add(J.G,(x+1,0*x)),step);mod=25
    def red(q):
        a=Fraction(str(q));return a.numerator*pow(a.denominator,-1,mod)%mod
    co=[red(u.polcoef(i)) for i in range(3)]
    def lift(z):return (z-(co[0]+co[1]*z+co[2]*z*z)*pow(co[1]+2*co[2]*z,-1,mod))%mod
    z0,z1=lift(0),lift(-1);y0,y1=red(v.subst(x,z0)),red(v.subst(x,z1))
    assert y0%5==16%5 and y1%5==z0%5==0
    t0=z0//5*pow(32,-1,5)%5;t1=y1//5*pow(int(J.F.deriv().subst(x,-1)),-1,5)%5
    log0,log1=(t0+t1)%5,-t1%5;assert (order,log0,log1)==(22,1,4)
    # Integral w, with w nonzero, requires q(w+1/w) to be square. Zero and
    # infinity both map to z=0. At w=1 the z coordinate has a pole.
    def q(t):return t**4-4*t**3-2*t**2+28*t-31
    squares={y*y%5 for y in range(5)};zs={0,None}
    for w in range(1,5):
        if q(w+pow(w,-1,5))%5 not in squares:continue
        zs.add(4*w*pow((w-1)**2,-1,5)%5 if w!=1 else None)
    assert zs=={0,3,None}
    centres=[(0,16),(0,-16),(8,336),(8,-336)]
    assert all(J.F.subst(x,z)==y*y for z,y in centres)
    assert {(z%5,y%5) for z,y in centres}=={(z,y) for z in zs if z is not None for y in range(5) if (int(J.F.subst(x,z))-y*y)%5==0}
    # The annihilator log1*dz/(2v)-log0*z*dz/(2v) is a unit on each
    # remaining disk, at infinity by its z coefficient. Chabauty's bound
    # gives at most one rational point per disk and each has a known point.
    assert log0 and all((log1-log0*z)%5 for z in zs if z is not None)
    return dict(prime=5,order=order,roots_mod25=[z0,z1],ordinates_mod25=[y0,y1],
                log_direction=[log0,log1],finite_centres=centres,infinity=True)

def main():
    import sympy as sp
    r,U=sp.symbols('r U');out=dict(rank=rank_bound(),disks=disks(),factors={});dest=ROOT/'dkms_reciprocal_chabauty.json'
    for row,(ident,sign) in ROWS.items():
        d=ROOT/row;form=json.loads((d/'dkms_model.json').read_text())['forms'][ident]
        f=sp.sympify(form.replace('^','**'));w=r+1 if sign==1 else -r;t=w+1/w
        q=t**4-4*t**3-2*t*t+28*t-31
        assert sp.cancel(sp.discriminant(f,U)-w**4*q)==0
        z=4/(t-2);square=(w-1/w)**2*q
        assert sp.cancel(sp.sympify(MODEL.replace('^','**')).subs('x',z)-256*square/(t-2)**6)==0
        # z=0 comes from w=0 or infinity; z=infinity comes from w=1.
        assert sp.factor(4*w-8*(w-1)**2)==sp.factor(-4*(2*w-1)*(w-2))
        rf=fmpq_mpoly(form.replace('U','k'),R);fibres=[]
        for ww in [Fraction(0),Fraction(1),Fraction(2),Fraction(1,2)]:
            rr=ww-1 if sign==1 else -ww
            us=mp_roots(rf,rr) if rr not in (-1,0) else []
            records=[h for uu in us if root(uu) for h in decode(row,rr,uu)]
            assert not records
            fibres.append(dict(r=str(rr),U=list(map(str,us)),traces=records))
        out['factors'][row]=dict(factor=ident,w=str(w),fibres=fibres)
    dest.write_text(json.dumps(out,indent=2));
    def record(rows):
        for row in rows:
            if row['family']!='four marks' or row['key'] not in ROWS:continue
            assert row['claimed_by']=='refl'
            s=f"{ROWS[row['key']][0]}: reciprocal genus-two quotient and 5-adic Chabauty: {dest}"
            if s not in row['excluded_components'].split('; '):row['excluded_components']='; '.join(filter(None,[row['excluded_components'],s]))
        return True
    join(record);print('rank one, five allowed rational quotient points;',len(ROWS),'factors excluded at every height')

if __name__=='__main__':main()
