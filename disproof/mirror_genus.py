"""Characteristic-zero tame ramification of a plane projection by Newton polygons.

A cluster with a simple leading root has its final ramification index. Repeated
roots are translated over their exact residue field and the polygon is repeated.
"""
from fractions import Fraction
from pathlib import Path
import cypari2
from cypari2 import Pari

class Projection:
    def __init__(self, par, f, base, fibre):
        self.par=par
        self.a=par.varlower('residue')
        self.a1=par.varhigher('second_residue')
        if not hasattr(Projection,'fast_gcd'):
            lib=next((Path(cypari2.__file__).resolve().parents[1]/'cypari2.libs').glob('libpari*.so*'))
            par.install('QXQX_gcd','GGG','mirror_nf_gcd',str(lib))
            Projection.fast_gcd=par('mirror_nf_gcd')
        self.h=par.varhigher('uniformizer')
        self.x=par.varhigher('branch')
        self.degree=int(f.poldegree(fibre))
        # Express the input in a fixed variable tower x > h > residue.
        self.F=par.Polrev([f.polcoef(i,fibre).subst(base,self.h) for i in range(self.degree+1)],self.x)
        self.base_degree=int(self.F.poldegree(self.h))

    def generator(self,poly,var):
        c=poly.pollead(var);n=int(poly.poldegree(var));K=(poly.subst(var,self.a/c)*c**(n-1)).simplify()
        return self.par.Mod(self.a,K)/c,K

    def sqfree(self,f):
        p=self.par; x=self.x; g=p.gcd(f,f.deriv(x)); q=(f/g).simplify(); n=1
        while q.poldegree(x)>0:
            common=p.gcd(q,g); z=(q/common).simplify()
            if z.poldegree(x)>0:yield z,n
            q=common;g=(g/q).simplify();n+=1

    def roots(self,c,K):
        p=self.par; x=self.x
        if int(c.poldegree(x))==1:
            yield 1,-c.polcoef(0,x)/c.polcoef(1,x),K
        elif K is None:
            for q,m in zip(*p.factor(c)):
                assert m==1;d=int(q.poldegree(x))
                if d==1:yield 1,-q.polcoef(0,x)/q.polcoef(1,x),None
                else:
                    root,mod=self.generator(q,x);yield d,root,mod
        else:
            # Usually a repeated characteristic root already lies in the residue field.
            for q,m in zip(*p.nffactor(K,c)):
                assert m==1;d=int(q.poldegree(x))
                if d==1:yield 1,-q.polcoef(0,x)/q.polcoef(1,x),K
                else:
                    mod=q.subst(x,self.a1);yield d,p.Mod(self.a1,mod),mod

    def cluster(self,F,m,K):
        h,x,p=self.h,self.x,self.par
        cs=[F.polcoef(i,x) for i in range(int(F.poldegree(x))+1)]
        pts=[(i,int(b.valuation(h))) for i,b in enumerate(cs) if b]; hull=[]
        assert pts[0][0]==0
        for i,j in pts:
            while len(hull)>=2:
                (a,b),(c,d)=hull[-2:]
                if (d-b)*(i-c)<(j-d)*(c-a):break
                hull.pop()
            hull.append((i,j))
        places={};count=0
        for (i,j),(i1,j1) in zip(hull,hull[1:]):
            slope=Fraction(j-j1,i1-i)
            if slope<=0:break
            count+=i1-i; n,e=slope.numerator,slope.denominator
            ch=p.Polrev([v.polcoef(j-(k-i)*n//e,h) if v and (k-i)*n%e==0 and j*e-(k-i)*n>=0 else 0 for k,v in enumerate(cs[i:i1+1],i)],x)
            for group,power in self.sqfree(ch):
                if power==1:
                    places[e]=places.get(e,0)+int(group.poldegree(x));continue
                for deg,root,newK in self.roots(group,K):
                    shifted=F.subst(h,h**e).subst(x,h**n*(x+root));scale=e*j+i*n
                    shifted=(shifted/h**scale).simplify()
                    for ee,nn in self.cluster(shifted,power,newK).items():
                        places[e*ee]=places.get(e*ee,0)+deg*nn
        assert count==m,(count,m)
        return places

    def profile(self,value,K=None):
        h,x,p=self.h,self.x,self.par; d=self.degree
        if value is None:
            f=(self.F.subst(h,1/h)*h**self.base_degree).simplify()
        else: f=self.F.subst(h,h+value)
        f0=f.subst(h,0); assert f0; counts={}; pole=d-int(f0.poldegree(x))
        if pole:
            reverse=p.Polrev([f.polcoef(d-i,x) for i in range(d+1)],x)
            counts.update(self.cluster(reverse,pole,K))
        for fac,m in self.sqfree(f0):
            if m==1:
                counts[1]=counts.get(1,0)+int(fac.poldegree(x));continue
            for deg,root,newK in self.roots(fac,K):
                for e,n in self.cluster(f.subst(x,x+root),m,newK).items():counts[e]=counts.get(e,0)+deg*n
        assert sum(counts.values())==d and all(n%e==0 for e,n in counts.items()),counts
        return {e:n//e for e,n in counts.items()}

    def at(self,value,K=None):
        return self.degree-sum(self.profile(value,K).values())

    def single_double(self,fac):
        for p0 in (101,103,107,109,113,127,131,137,139,149):
            for r in self.par.polrootsmod(fac,p0):
                f=self.F.subst(self.h,r)
                if f.poldegree(self.x)==self.degree and self.par.gcd(f,f.deriv(self.x)).poldegree(self.x)==1:return True
        return False

    def genus(self):
        p=self.par;h=self.h;x=self.x;d=self.degree;disc=self.F.poldisc(x); total=0
        for fac,mul in zip(*p.factor(disc)):
            n=int(fac.poldegree(h));m=int(mul)
            if m==1:total+=n;continue
            if n==1:total+=self.at(-fac.polcoef(0,h)/fac.polcoef(1,h));continue
            root,K=self.generator(fac,h);f=self.F.subst(h,root)
            def kgcd(a,b):
                A=a.lift(self.a); B=b.lift(self.a)
                # QXQX_gcd works modulo a monic integral defining polynomial.
                if K.pollead(self.a)==1:
                    return self.fast_gcd(A,B,K).subst(self.a,p.Mod(self.a,K))
                return p.gcd(a,b)
            # A reduction with only one common root gives a rigorous bound in characteristic zero.
            full=f.poldegree(x)==d
            if full and self.single_double(fac):total+=n*(m%2);continue
            gd=kgcd(f,f.deriv(x)); g=int(gd.poldegree(x));
            if full and g==1: r=m%2
            elif full and g==m: r=m
            elif full and m==2*g and kgcd(gd,gd.deriv(x)).poldegree(x)==0 and kgcd(gd,self.F.deriv(h).subst(h,root)).poldegree(x)==g:r=0
            else:r=self.at(root,K)
            total+=n*r
        total+=self.at(None);assert total%2==0,total
        return 1-d+total//2
