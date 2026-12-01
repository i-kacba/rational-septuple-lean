"""Identify the live cubic quotient with a rank-zero elliptic curve and check every exceptional fibre."""
from four_height import *
from flint import fmpq,fmpq_poly
from cypari2 import Pari
from fractions import Fraction
def clear(f):
    return [int(c*f.denom()) for c in f.coeffs()]
def interpolate(data):
    mod=fmpq_poly([1]);rem=fmpq_poly([]);x=fmpq_poly([0,1])
    for a,b in data:
        rem+=mod*((b-rem(a))/mod(a));mod*=x-a
    s,t=mod,rem;u,v=fmpq_poly([]),fmpq_poly([1])
    while 2*t.degree()>=len(data):
        q,w=divmod(s,t);s,t=t,w;u,v=v,u-q*v
    z=v.leading_coefficient();return t/z,v/z
def mp(f):return R.from_dict({(0,i):c for i,c in enumerate(f.coeffs()) if c})
def main():
    key='a14f69d834d85649';qdata=json.loads(Path('four_quotient.json').read_text())[key];F=fmpq_mpoly(qdata['F'],R);u,r=R.gens();par=Pari();Y=par('x')
    proj=next(s for d,s in load_rows()['0,565,605,607']['factors'] if tag(s)==key);original=fmpq_mpoly(proj,R)
    samples=[[],[],[]]
    for a in range(3,68):
        v=par(2*a-1)/(a+1);m=sum(par(str(c))*Y**int(i) for (i,j),c in F.subs({'r':a}).to_dict().items())
        h=Y**3-par(3)/2*v*Y-v*(v-1)
        if not par.polisirreducible(m):continue
        emb=par.nfisincl(h,m,1);assert emb
        for i in range(3):samples[i].append((a,fmpq(str(emb.polcoef(i)))))
        if len(samples[0])>=48:break
    functions=list(map(interpolate,samples))
    common=prod(mp(b) for a,b in functions);N=sum((u**i)*mp(a)*(common//mp(b)) for i,(a,b) in enumerate(functions));g=N.gcd(common);N=N//g;D=common//g
    # X=N/D, v=(2r-1)/(r+1); X^3=(3/2)vX+v(v-1). This is an exact polynomial identity.
    U=2*r-1;V=r+1;identity=2*V**2*N**3-3*U*V*N*D**2-2*U*(U-V)*D**3
    assert not identity%F
    E=par.ellinit([3,0,-8,0,0]);rank=par.ellrank(E);torsion=par.elltors(E);assert int(rank[0])==int(rank[1])==0 and int(torsion[0])==9
    tors=[];P=torsion[2][0];rvals=set()
    for i in range(9):
        pt=par.ellmul(E,P,i);tors.append(str(pt))
        if i:
            v=Fraction(str(pt[1]))/8
            if v!=2:rvals.add((v+1)/(2-v))
    d=fmpq_poly([D.to_dict().get((0,j),0) for j in range(int(D.degrees()[1])+1)]);poles=set(ratroots(d))|{Fraction(-1)};trace=[]
    for a in sorted(rvals|poles):
        if a in (-1,0,1,Fraction(1,2)):trace.append([str(a),'marked guard']);continue
        z=original.subs({'r':fmpq(a.numerator,a.denominator)});co=fmpq_poly([z.to_dict().get((j,0),0) for j in range(int(z.degrees()[0])+1)]);ks=ratroots(co)
        p=a*a-1;q=(2*a-1)/(a-1)**2
        ok=[b for b in ks if b not in (0,1) and p*b!=q and root(1+p*b) and root(1+q/b)]
        trace.append([str(a),list(map(str,ks)),list(map(str,ok))])
    data=dict(N=str(N),D=str(D),denominator_factors=str(D.factor()),rank=str(rank),torsion=tors,finite_r=sorted(map(str,rvals)),poles=sorted(map(str,poles)),trace=trace)
    Path('four_elliptic.json').write_text(json.dumps(data,indent=1));print(data,flush=True)
if __name__=='__main__':
    from math import prod
    main()
