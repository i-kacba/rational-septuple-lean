"""Exact Hensel certificates in scaled unit coordinates. No iteration history is needed."""
from four_dyadic_model import *
from math import gcd
from gmpy2 import mpq,mpz,remove
import sys
def vp(a,p):
    if a==0:return 10000
    x=mpq(a);n=mpz(abs(x.numerator));d=mpz(x.denominator)
    if p==2:return int(n.bit_scan1())-int(d.bit_scan1())
    return int(remove(n,p)[1])-int(remove(d,p)[1])
def rank_bound(J,p):
    A=[[mpq(g) for g in row] for row in J];r=len(J);order=list(range(7));worst=0
    for i in range(r):
        e,k,j=min((vp(A[k][j],p),k,j) for k in range(i,r) for j in range(i,7))
        if e>=10000:return e
        A[k],A[i]=A[i],A[k];order[i],order[j]=order[j],order[i]
        for row in A:row[i],row[j]=row[j],row[i]
        for k in range(i+1,r):
            h=A[k][i]/A[i][i];assert vp(h,p)>=0
            A[k]=[x-h*y for x,y in zip(A[k],A[i])]
        worst=max(worst,e)
    return worst
def certify(key,p,w,u,sys_eq):
    F=[];J=[]
    for eq in sys_eq:
        coeff=[(m,c,vp(c,p)+sum(a*b for a,b in zip(m,w))) for m,c in terms(eq)]
        h=min(e for m,c,e in coeff);G=[0]*7;f=0
        for m,c,e in coeff:
            unit=c//p**vp(c,p);z=unit*p**(e-h)*prod(t**k for t,k in zip(u,m));f+=z
            for i,k in enumerate(m):
                if k:G[i]+=k*z//u[i]
        F.append(f);J.append(G)
    n=min(vp(f,p) for f in F);d=rank_bound(J,p)
    if n<=2*d:return None
    x=[mpq(t)*mpq(p)**k for t,k in zip(u,w)];reliable=n-d
    for i,j in combinations(range(7),2):
        if vp(x[i]-x[j],p)>=reliable+min(w[i],w[j]):return None
        q=1+x[i]*x[j];v=vp(q,p);prec=3 if p==2 else 1
        if v+prec>reliable+w[i]+w[j] or v%2:return None
        unit=mpq(q)/mpq(p)**v;mod=8 if p==2 else p;res=int(unit.numerator)*pow(int(unit.denominator),-1,mod)%mod
        if (res!=1 if p==2 else pow(res,(p-1)//2,p)!=1):return None
    for mk in key:
        k=ALL_MARKS[mk]
        if k[0]=='P':
            B=sum(k[3],());m=prod(x[i] for i in B)
            if vp(m-1,p)>=reliable+sum(w[i] for i in B):return None
    return [int(n),int(d)]
def main():
    keys=target();p=int(sys.argv[1]);out={};bad=[]
    if sys.argv[2:]==['--replay']:
        data=json.loads(Path(f'four_local_cert_{p}.json').read_text())
        for k in keys:
            if key_string(k) not in data:continue
            v=data[key_string(k)];assert v['system']=='original' and all(u%p for u in v['u'])
            assert certify(k,p,v['w'],v['u'],equations(k))==[v['n'],v['e']],k
        assert data.keys()<=set(map(key_string,keys));print('original equation certificates replayed',len(data),'prime',p);return
    for fn in sys.argv[2:]:
        for line in open(fn):
            idx,old_n,old_e,*v=map(int,line.split());k=keys[idx];s=key_string(k);w=v[:7];u=v[7:]
            if s in out:continue
            # Verify the original equations directly whenever their precision suffices.
            for name,sys_eq in zip(('original','vieta'),systems(k)):
                proof=certify(k,p,w,u,sys_eq)
                if proof:out[s]=dict(w=w,u=u,n=proof[0],e=proof[1],system=name);break
            else:bad.append([idx,old_n,old_e])
    Path(f'four_local_cert_{p}.json').write_text(json.dumps(out));print(p,'certified',len(out),'rejected',bad,'originals',sum(v['system']=='original' for v in out.values()))
if __name__=='__main__':main()
