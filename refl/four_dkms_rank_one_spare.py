"""Check the spare of the rank-one quadratic projection on row 315,561,596,597."""
import json
from fractions import Fraction
from cypari2 import Pari
from flint import fmpq_mpoly_ctx,fmpq_mpoly
from four_expensive_mixed import source
from four_low_physical import coeffs
from four_low_queue import ROOT
from four_height import R

ROW='315,561,596,597'
IDENT='488a6d82a178117c'

def run():
    p=Pari();p.allocatemem(48<<20,512<<20,silent=True)
    d,U,r=map(p,['x','y','z'])
    path=ROOT/ROW
    model=json.loads((path/'dkms_model.json').read_text())
    F=p(model['forms'][IDENT].replace('U','y').replace('r','z'))
    K=p.Mod(U,F/F.pollead(U))
    def field_poly(f):
        return p.Polrev([p(str(g).replace('k','y').replace('r','z')).subst(U,K) for g in coeffs(f)],d)
    distinguished,known,D,lmn,num,den,systems,guards=source(ROW)
    assert distinguished==3 and num is None
    i,j,m=model['pairs'][IDENT][0]
    assert m==1
    a,b=field_poly(systems[0][i]),field_poly(systems[1][j])
    # Interpolate a candidate degree-one common root at simple quadratic
    # places. Exact substitution proves the candidate and a good fibre
    # of gcd degree one bounds the generic degree from above.
    import sympy as sp
    t=sp.Symbol('z');samples=[[],[]]
    for rr in range(3,130):
        mod=F.subst(r,rr)
        if mod.poldegree(U)!=2 or not mod.polisirreducible():continue
        def at(f):
            cs=[p.Mod(f.polcoef(i,d).lift().subst(r,rr),mod) for i in range(int(f.poldegree(d))+1)]
            return p.Polrev(cs,d)
        aa,bb=at(a),at(b)
        if aa.poldegree(d)!=a.poldegree(d) or bb.poldegree(d)!=b.poldegree(d):continue
        G=p.gcd(aa,bb)
        if G.poldegree(d)!=1:continue
        z0=(-G.polcoef(0,d)/G.polcoef(1,d)).lift()
        for j in (0,1):samples[j].append((rr,sp.Rational(str(z0.polcoef(j,U)))))
        count=len(samples[0])
        if count%4 or count<8:continue
        co=[sp.rational_interpolate(v,count//2-1,X=t) for v in samples]
        d0=sum(p(str(c).replace('**','^'))*K**j for j,c in enumerate(co))
        if a.subst(d,d0)==0 and b.subst(d,d0)==0:break
    else:raise ArithmeticError('common root not reconstructed')
    def value(f):return field_poly(f).subst(d,d0)
    def board(i):return value(fmpq_mpoly_ctx.get(('d','U','r')).from_dict({ij[1:]:v for ij,v in known[i].to_dict().items()}))
    l,h,n=map(value,lmn)
    scale=value(D)
    base={t:board(t) for t in (4,5,6)}
    def elementary(vs):
        es=[1,-h/l,n/l]
        for x in vs:es=[a+b*x for a,b in zip(es+[0],[0]+es)]
        return es
    _,s1,s2,s3,s4,s5=elementary([base[4],base[5],base[6]])
    # The other two DKMS core marks define the siblings. Check the third
    # core mark directly on their scaled elementary symmetric functions.
    assert (scale**2*s1-s5)**2==4*scale**3*(scale**2+scale*s2+s4)
    qs=[]
    for j in (5,6):
        _,s1,s2,s3,s4=elementary([d0,base[j]])
        A=scale**2-s4;B=scale**2*s1
        qs.append(A*A*d*d+(2*A*B-4*scale**3*(scale*s1+s3))*d+B*B-4*scale**3*(scale**2+scale*s2+s4))
    _,s1,s2,s3=elementary([base[4]])
    qs.append(scale*d*d+(-2*scale*s1-4*s3)*d+scale*s1**2-4*(scale**2+scale*s2))
    g=p.gcd(p.gcd(*qs[:2]),qs[2]);g/=g.pollead(d)
    print('common spare',g.poldegree(d),flush=True)
    assert g.poldegree(d)==1
    u0=-g.polcoef(0,d)
    board_collisions=[label for label,guard in guards if not value(guard)]
    others=[d0,*base.values()]
    assert u0 and scale and all(u0!=j and scale+u0*j for j in others)
    assert l*u0**2+h*u0+n and l*scale**2-h*scale*u0+n*u0**2
    delta=(h*h-4*l*n)/(l*l)
    norms={name:str(p.factor(t.norm())) for name,t in (('scale',scale),('sibling discriminant',delta),('product',delta*scale))}
    # For A+B*w above an unramified ordinate, one conjugate has the
    # smaller order of A and B*w. The norm gives the other one's order.
    # At a ramified ordinate there is one geometric point with norm order.
    sq=25*r**4+124*r**3+214*r*r+124*r+25
    b0=-F.polcoef(1,U)/(2*F.polcoef(2,U));b1=r**2*(r+3)*(3*r+1)/(2*F.polcoef(2,U))
    assert (K-b0)**2==b1*b1*sq
    def orders(f):
        if not f:return {}
        matrix=p.factor(f)
        out={str(v):(int(e),int(v.poldegree(r))) for v,e in zip(matrix[0],matrix[1])}
        out['infinity']=(-int(f.poldegree(r)),1)
        return out
    def branches(val):
        poly=val.lift();u1=poly.polcoef(1,U)
        a,b=poly.polcoef(0,U)+u1*b0,u1*b1
        A,B,N,Q=map(orders,(a,b,val.norm(),sq))
        count=0
        for key in A.keys()|B.keys()|N.keys()|Q.keys():
            v=N.get(key,(0,0))[0];q=Q.get(key,(0,0))[0]
            degree=next(tab[key][1] for tab in (N,Q,A,B) if key in tab)
            if q%2:count+=degree*(v%2)
            else:
                m=min(A.get(key,(0,0))[0] if a else 10**9,(B.get(key,(0,0))[0]+q//2) if b else 10**9)
                count+=degree*((m%2)+((v-m)%2))
        return count
    branch=[branches(z) for z in (scale,delta,scale*delta)]
    assert all(branch) and sum(branch)%2==0
    genus=1+sum(branch)//2
    print('branch counts and full genus',branch,genus,flush=True)
    print('board guards vanishing:',board_collisions,'norms',norms,flush=True)
    out=dict(d=str(d0.lift()),spare_gcd=[str(g.polcoef(j,d).lift()) for j in range(int(g.poldegree(d))+1)],
             square_norm_factors=norms,vanishing_guards=board_collisions,branch_counts=branch,genus=genus)
    (path/'rank_one_spare.json').write_text(json.dumps(out,indent=2))
def multiples():
    from collections import Counter
    from four_low_lifts import P,X,field,functions,values
    from four_rank_one_saturation import audit
    from four_height import root
    from four_expensive_mixed import decode
    coeff=[0,1,0,-9,7];gen=[3,4];tor=[1,0];E=P.ellinit(coeff);Y=field(coeff)
    u=(16*X-66)/10;v=64*Y/10
    r=(v+P(62)/5*u+62)/(u**2-25)
    w=u*r**2-5-P(62)/5*r
    assert w*w==25*r**4+124*r**3+214*r*r+124*r+25
    path=ROOT/ROW
    form=fmpq_mpoly(json.loads((path/'dkms_model.json').read_text())['forms'][IDENT].replace('U','k'),R)
    c,b,a=[sum(int(z)*r**j for (i,j),z in form.to_dict().items() if i==n) for n in range(3)]
    U=(-b+r**2*(r+3)*(3*r+1)*w)/(2*a)
    assert a*U**2+b*U+c==0
    fs=list(map(functions,(r,U)))
    out=[];counts=Counter()
    for n in range(-60,61):
        for j,t in enumerate(([0],tor)):
            rr,uu=values(E,E.elladd(E.ellmul(gen,n),t),fs)
            item=dict(n=n,t=j)
            if rr is None or uu is None or rr in (-1,0,1) or uu in (0,1):status='chart guard'
            else:
                D=(rr*rr*uu-1)*(uu-1)*(rr*rr*uu-(1+rr)**2)*(1+rr)**2
                assert root(uu) is not None
                if not D:status='zero scale'
                elif root(D) is None:status='nonsquare scale'
                else:
                    item['trace']=decode(ROW,rr,uu);status='decoded'
            if abs(n)<=3:item.update(r=str(rr),U=str(uu))
            item['status']=status;counts[status]+=1;out.append(item)
    answer=dict(ident=IDENT,generator=gen,torsion=tor,rank_bounds=list(map(int,E.ellrank()[:2])),
                saturation=audit(coeff,gen,tor),counts=counts,multiples=out)
    print(ROW,dict(counts),flush=True)
    (path/'rank_one_multiples.json').write_text(json.dumps(answer,indent=2))

if __name__=='__main__':
    import sys
    (multiples if '--multiples' in sys.argv else run)()
