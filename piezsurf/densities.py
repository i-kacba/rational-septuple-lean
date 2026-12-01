from regseven_ref import forms
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(n+1) if s[i]]
def leg(x,l):
    x%=l
    if x==0: return 0
    return 1 if pow(x,(l-1)//2,l)==1 else -1
out=[]
for l in primes(200)[1:]:
    pts=[(x,1) for x in range(l)]+[(1,0)]
    e=0; full=0; tot=0
    for (p,q) in pts:
        for (r,s) in pts:
            F1,F2,F3,F4=forms(p,q,r,s)
            ok=[leg(F,l)!=-1 for F in (F1,F2,F3,F4)]
            tot+=1; e+=ok[0] and ok[1]; full+=all(ok)
    out.append((l,e/tot,full/tot))
for l,e,f in out: print(l,'edge %.3f'%e,'full %.4f'%f)
