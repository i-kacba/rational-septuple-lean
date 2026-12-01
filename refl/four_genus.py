"""Arithmetic genus on P1 x P1, corrected by local delta-invariants in characteristic zero."""
from four_height import *
from math import comb
from cypari2 import Pari
from flint import fmpq
import sys
par=Pari();par.allocatemem(64000000,400000000,silent=True)
T=par('four_alg');Z=par.varhigher('four_root');ZERO=par(0)
class Unresolved(Exception):pass
def poly(co):
    if not co:return ZERO
    return par.Polrev([co.get(i,0) for i in range(max(co)+1)],Z)
def shifted(f,a,axis):
    if not a:return f
    out={};power=[1]
    for j in range(max(ij[axis] for ij in f)):power.append(power[-1]*a)
    for (i,j),v in f.items():
        n=(i,j)[axis]
        for z in range(n+1):
            ix=(z,j) if axis==0 else (i,z)
            out[ix]=out.get(ix,0)+v*comb(n,z)*power[n-z]
    return {i:v for i,v in out.items() if v}
def absolute_root(q):
    q=q/q.content();d=int(q.poldegree());lead=q.pollead()
    field=q.subst(T,T/lead)*lead**(d-1)
    assert field.pollead()==1 and field.denominator()==1
    return par.Mod(T,field)/lead,field

def residuals(g,field):
    # Only repeated roots can lead to singularities after blowing up.
    if g.poldegree()<2:return
    g0=par.gcd(g,g.deriv(Z))
    if g0.poldegree()<1:return
    fac=par.factor(g0) if field is None else par.nffactor(field,g0)
    for q in fac[0]:
        n=int(q.poldegree())
        if n==1:yield -q.polcoef(0)/q.polcoef(1),field,1,None
        elif field is None:
            a,v=absolute_root(q.subst(Z,T));yield a,v,n,None
        else:
            equation,alpha,k=par.rnfequation(field,q,1)
            generator,absolute=absolute_root(equation.subst(Z,T))
            old=alpha.lift().subst(Z,generator)
            point=generator-k*old
            def embed(v):return v.lift().subst(T,old)
            assert not sum(embed(q.polcoef(i,Z))*point**i for i in range(n+1))
            yield point,absolute,n,embed
def change_field(f,embedding):
    return {ij:embedding(v) for ij,v in f.items()} if embedding else f
def resolve(f,field,depth=0):
    m=min(i+j for i,j in f)
    if m<2:return 0
    assert depth<48
    delta=m*(m-1)//2
    tangent=poly({i:c for (i,j),c in f.items() if i+j==m})
    # x=t*y chart; infinity uses the complementary t=x*y chart at y=0.
    if m-int(tangent.poldegree())>=2:
        blown={(j,i+j-m):v for (i,j),v in f.items()}
        delta+=resolve(blown,field,depth+1)
    for a,ext,n,embed in residuals(tangent,field):
        blown={(i,i+j-m):v for (i,j),v in f.items()}
        delta+=n*resolve(shifted(change_field(blown,embed),a,0),ext,depth+1)
    return delta
def fibre(f,field,degree):
    g=poly({i:c for (i,j),c in f.items() if j==0})
    assert g
    delta=0
    if degree-int(g.poldegree())>=2:
        delta+=resolve({(degree-i,j):v for (i,j),v in f.items()},field)
    for a,ext,n,embed in residuals(g,field):
        delta+=n*resolve(shifted(change_field(f,embed),a,0),ext)
    return delta
def epart(f,fac,order,degree):
    # Use the binary discriminant. Change the ordinate by PGL2 to keep the fibre finite.
    # A good finite residue with a single double root bounds the characteristic-zero
    # fibre gcd by degree one. Its discriminant is already known to vanish there.
    if int(fac.poldegree())>=3:
        from flint import nmod_poly
        xx=[int(fac.polcoef(i)) for i in range(int(fac.poldegree())+1)]
        for p in (101,103,107,109,113,127,131,137,139,149,151,157,163,167,173):
            prev=nmod_poly(xx,p)
            if prev.degree()!=len(xx)-1:continue
            for a,_ in prev.roots():
                b=int(a);co=[0]*(degree+1)
                for (i,j),c in f.items():co[i]=(co[i]+int(c)*pow(b,j,p))%p
                red=nmod_poly(co,p)
                if red.degree()==degree and red.gcd(red.derivative()).degree()==1:return order//2
    z0,fac=absolute_root(fac)
    co={i:0 for i in range(degree+1)};co1=co.copy()
    for (i,j),c in f.items():
        co[i]+=c*z0**j
        if j:co1[i]+=j*c*z0**(j-1)
    P=poly(co);D=poly(co1)
    if P.poldegree()<degree:
        a=0
        while not P.subst(Z,a):a+=1
        def twist(g):return poly({degree-i:g.subst(Z,Z+a).polcoef(i) for i in range(degree+1)})
        P,D=twist(P),twist(D)
    gcd0=par.gcd(P,P.deriv(Z));deg=int(gcd0.poldegree())
    if deg==order:return 0
    if deg==1:return order//2
    if par.gcd(gcd0,gcd0.deriv(Z)).poldegree()==0:
        sing=int(par.gcd(gcd0,D).poldegree())
        if order in (deg+sing,deg+sing+1):return sing
    return fibre(shifted(f,z0,1),fac,degree)
def get_genus(s):
    f=fmpq_mpoly(s,R);dk,dr=map(int,f.degrees())
    if dk==1:return {'low':0,'high':0,'exact':True,'abs_certificate':'linear'}
    c={(int(i),int(j)):par(int(v)) for (i,j),v in f.to_dict().items()};disc=f.discriminant('k');components=disc.factor()[1]
    low=high=(dk-1)*(dr-1);trace=[];simple_place=False
    # A smooth rational point on an irreducible Q-factor proves geometric integrality.
    for a in range(-4,5):
        for b in range(-4,5):
            if not f(b,a) and (f.derivative('k')(b,a) or f.derivative('r')(b,a)):simple_place=True;break
        if simple_place:break
    witness='rational smooth point' if simple_place else None
    index=gcd(dk,dr)
    for a in range(2,13):
        if index==1:break
        pol=fmpq_poly([int(f.subs({'r':a}).to_dict().get((i,0),0)) for i in range(dk+1)])
        if pol.degree()!=dk:continue
        for g,v in pol.factor()[1]:
            if v==1:index=gcd(index,g.degree())
    if index==1 and not witness:witness='coprime degrees of rational divisors'
    for fac,v in [*components,(None,2*(dk-1)*dr-int(disc.degrees()[1]))]:
        order=int(v)
        if order<2:continue
        n=1 if fac is None else int(fac.degrees()[1])
        try:
            if fac is None:delta=fibre({(i,dr-j):v for (i,j),v in c.items()},None,dk);label='infinity'
            else:
                q={int(j):par(int(z)) for (_,j),z in fac.to_dict().items()}
                if n==1:
                    a=-q.get(0,0)/q[1];label=str(a);delta=fibre(shifted(c,a,1),None,dk)
                else:
                    t=sum(z*T**j for j,z in q.items());label='deg '+str(n);delta=epart(c,t,order,dk)
            assert 0<=2*delta<=order,(label,delta,order)
            low-=delta*n;high-=delta*n;trace.append([label,n,order,delta])
        except (Unresolved,ArithmeticError) as ex:
            low-=(order//2)*n;trace.append(['open: '+str(ex)[:80],n,order,None])
    return {'low':int(low),'high':int(high),'exact':low==high,'abs_certificate':witness,'fibres':trace}
def main():
    rows=load_rows();base=Path('four_genera');base.mkdir(exist_ok=True)
    fs={s:tuple(d) for row in rows.values() for d,s in row['factors'] if s not in EXCLUDED}
    for s in sorted(fs,key=lambda t:(fs[t],len(t))):
        dest=base/(tag(s)+'.json')
        if dest.exists():continue
        ans=get_genus(s);dest.write_text(json.dumps(ans));print(tag(s),fs[s],ans['low'],ans['high'],ans['abs_certificate'],flush=True)
if __name__=='__main__':main()
