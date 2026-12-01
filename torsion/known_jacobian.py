from selmer import *

def kernel(space,dim):
    basis=[]
    for j in range(dim):
        if j in space.rows:continue
        v=1<<j
        for k,row in sorted(space.rows.items()):
            if (v&row).bit_count()%2:v^=1<<k
        basis.append(v)
    return basis

def phys_zero():
    initial=xs[-1];x0=-1/initial;tail=[t for t in xs if t!=initial];L=initial*prod(1+t*x0 for t in tail);ell=sf(L);beta=[-ell*t/(1+t*x0) for t in tail];b0=beta[0];beta=[b-b0 for b in beta];den=lcm(*(b.denominator for b in beta));sc=prod(l**((e+1)//2) for l,e in factors(den).items());rt=[int(b*sc*sc) for b in beta];g=prod(l**(e//2) for l,e in factors(gcd(*rt)).items());return (ell*initial-b0)*F(sc,g)**2

def bit(v,S):
    v=F(v);n=v.numerator*v.denominator;b=int(n<0);n=abs(n)
    for j,ell in enumerate(S[1:],1):
        while n%ell==0:n//=ell;b^=1<<j
    assert isqrt(n)**2==n
    return b

def main():
    rr=model(xs[-1]);vf,restr=compute(False);n=len(vf);masks=[0]
    for v in kernel(restr,4*n):masks += [m^v for m in masks]
    assert len(masks)==128
    f=prod(x-r for r in rr);counts=[]
    for pp in (47,59,67):
        ff=f*p.Mod(1,pp);assert p.poldegree(p.gcd(ff,p.deriv(ff)))==0
        pol=p.hyperellcharpoly(ff);counts.append(int(p.subst(pol,x,1)));print('good prime',pp,'Frobenius',pol,'#J(Fp)',counts[-1]);
        if pp==59:assert p.polisirreducible(pol)
    assert gcd(*counts)==32
    wk=BinarySpace()
    for u in rr+[phys_zero()]:
        block=sum(bit(u-r if u!=r else prod(r-q for q in rr if q!=r),vf)<<(i*n) for i,r in enumerate(rr[:4]));wk.add(block)
        if u==rr[-1]:assert len(wk)==3
    assert len(wk)==4
    for i in range(1,6):
        for j in combinations(sorted(set(range(1,6))-{i}),2):
            k=sorted(set(range(1,6))-{i}-set(j));
            if j[0]>k[0]:continue
            groups=[(0,i),j,k];good=[]
            for m in masks:
                v=[m>>(a*n)&((1<<n)-1) for a in range(4)];v += [reduce(int.__xor__,v),0]
                if all(v[a]==v[b] for a,b in groups):good.append(m)
            assert all(wk.reduce(m)==0 for m in good)
            print('Richelot splitting',groups,'eligible Kummer classes',len(good))
if __name__=='__main__':main()
