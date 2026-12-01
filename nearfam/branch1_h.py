import sympy as s
from branch1 import l, S, r, A, C, B1, B2, fifths, squarefree_poly

Q=A*(l*l-1) # P4=ab*d_-*d_+, since sqrt(1+d_-*d_+)=lambda
m,p=fifths(r,l,S)
c=S+C
M=S+(2*r*r-1)*c
g=m*p+1
h=c*p+1
S42=s.factor((Q**2-6*Q-3-4*S*M)**2-64*r*r*B1*B2)
print('S42',S42,flush=True)
den=s.fraction(S42)[1]
for f,j in s.factor_list(s.fraction(S42)[0],S)[1]:
    d=s.degree(f,S)
    if d:
        pF=s.Poly(f,S)
        print('F',d,f,flush=True)
        if d==2:
            print('F discriminant',s.factor(pF.discriminant()),flush=True)
            print('m*p remainder',s.factor(s.rem(s.fraction(s.cancel(g))[0],f,S)),flush=True)
            H=s.fraction(s.cancel(h))[0]
            N=s.factor(pF.resultant(s.Poly(H,S)))
            print('last norm',N,flush=True)
            print('norm gcd fdisc',s.factor(s.gcd(N,pF.discriminant())),flush=True)
            print('norm gcd LC',s.factor(s.gcd(N,pF.LC())),flush=True)
            print('norm odd factor',squarefree_poly(N,l), flush=True)
            print('lambda=-2',s.factor(f.subs(l,-2)),flush=True)


def ramification(u,v,D):
    """Branch of adjoining sqrt(u+v*y) to Q(l,y), y^2=D squarefree, even degree."""
    D=s.Poly(D,l)
    u,v,N=[tuple(s.Poly(w,l) for w in s.fraction(s.cancel(q))) for q in (u,v,u*u-v*v*D.as_expr())]
    pols={s.Poly(f,l).monic() for h in (*u,*v,*N,D) for f,_ in h.factor_list()[1]}
    def val(f,p):
        if p is None:
            return -f.degree()
        n=0
        while f.rem(p).is_zero:
            f=f.exquo(p)
            n+=1
        return n
    def vQ(f,p):
        return val(f[0],p)-val(f[1],p)
    out=0
    for p in sorted(pols,key=lambda f:(f.degree(), str(f.as_expr())))+[None]:
        d=1 if p is None else p.degree()
        n=vQ(N,p)
        if p is not None and D.rem(p).is_zero:
            vals=[n]
        else:
            m=min(vQ(u,p), vQ(v,p)-(D.degree()//2 if p is None else 0))
            vals=[m,n-m]
            assert n >= 2*m
        if any(i%2 for i in vals):
            out+= d*sum(i%2 for i in vals)
            print('last radical, odd at',p.as_expr() if p is not None else 'infinity',vals,'contributes',d*sum(i%2 for i in vals),flush=True)
    print('branch places',out,'total genus',s.degree(D.as_expr(),l)-3+out//2,flush=True)


pF=s.Poly(s.fraction(S42)[0],S)
D=(5*l**4+10*l**2+1)*(5*l**4-22*l**2+33)
square=s.cancel(pF.discriminant()/D)
factor=s.factor_list(s.fraction(square)[0],l)
G=s.sqrt(factor[0])*s.prod(f**(e//2) for f,e in factor[1])
assert s.cancel(G**2-square)==0
Z=s.symbols('Z')
Sfunc=(-pF.nth(1)+G*Z)/(2*pF.nth(2))
Hnum,Hden=s.fraction(s.cancel(h))
assert not Hden.has(S)
hh=s.Poly(s.expand(Hnum.subs(S,Sfunc)),Z).rem(s.Poly(Z*Z-D,Z))
ramification(s.cancel(hh.nth(0)/Hden),s.cancel(hh.nth(1)/Hden),D)
