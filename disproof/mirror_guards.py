"""Check which resultant components survive all ordinary guards at a smooth modular point."""
from mirror_planes import ROOT, Pari, sp, combinations, json, Path
import sys

def check(p,model,poly,primes):
    x,y,w=(p(v) for v in ('x','y','w')); gx=poly.deriv(x);gy=poly.deriv(y)
    left,right=map(p,model['remaining'])
    for q in primes:
        mod=p.Mod(1,q);F=poly*mod;occ=0
        for j in range(q):
            Y=j*mod;fy=F.subst(y,Y)
            if not fy:continue
            for X in p.polrootsmod(fy,q):
                U=int(X);L=U*(1+2*j-j*j-U)%q;v=j*j%q;D=L*(1-L)%q
                if not U or not v or not D:continue
                if not gx.subst(x,X).subst(y,Y) and not gy.subst(x,X).subst(y,Y):continue
                ff=[f.subst(x,X).subst(y,Y) for f in (left,right)];h=p.gcd(*ff)
                if not h or h.poldegree(w)<=0:continue
                for W in p.polrootsmod(h,q):
                    k=int(W)
                    if not k:continue
                    ns=[1,U,L*pow(U,-1,q),v,L*pow(v,-1,q),k,L*pow(k,-1,q)]
                    ns=[(n-L)%q for n in ns];occ+=1
                    if 0 not in ns and len(set(ns))==7 and all((D+a*b)%q for a,b in combinations(ns,2)):
                        # w simple in the joint fibre and resultant simple along this component.
                        if any(hh.deriv(w).subst(w,W) for hh in ff):return (q,U,j,k)
    return None

def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    cache=Path(sys.argv[1]);primes=(13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103)
    chosen=sys.argv[2:]
    files=sorted(cache.glob('*.json'))
    for path in files:
        key=path.stem
        if chosen and key not in chosen:continue
        model_path=ROOT/'regconf'/('mirror_'+key.replace(',','_')+'.json')
        if not model_path.exists():continue
        model=json.loads(model_path.read_text())
        for i,(pol,e) in enumerate(json.loads(path.read_text())):
            f=p(pol.replace('**','^').replace('u','x'));print(key,i+1,check(p,model,f,primes),flush=True)

if __name__=='__main__':main()
