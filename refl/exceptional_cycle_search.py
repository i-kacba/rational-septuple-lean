from exceptional_cycle import x,y,z,f,s,Path
from mw_search import p as pari,Q,sq,sqrtq,certify
import sys,json
from math import gcd
P=s.sympify(Path('exceptional_cycle_plane.txt').read_text()); terms=s.Poly(P,x,y).terms()
def residues(p):
    value=lambda a,b:a*a*(1+2*b-b*b-a*a)%p
    sqrs={a*a%p for a in range(p)}
    good=set();edge={}
    for a in range(p):
        for b in range(p):
            t=value(a,b)
            if t in sqrs and (1-t)%p in sqrs:edge.setdefault((a,t),set()).add(b)
    powers=[[pow(a,i,p) for i in range(16)] for a in range(p)]
    allowedxy={(a,b) for (a,t),S in edge.items() for b in S if sum(int(k)*powers[a][i]*powers[b][j] for (i,j),k in terms)%p==0}
    for a,b in allowedxy:
        t=value(a,b)
        if any((b,c) in allowedxy and (c,a) in allowedxy and value(c,a)==t for c in edge.get((b,t),())):good.add(a)
    return sorted(good)
def check(a):
    YY=pari('y');pol=sum(pari(str(k))*pari(str(a))**i*YY**j for (i,j),k in terms); roots=list(pari.polrootsrat(pol)) if hasattr(pari,'polrootsrat') else [h for h,m in zip(*pari.factor(pol)) if h.poldegree()==1];out=[]
    for g in roots:
        b=Q(str(-g.polcoef(0)/g.polcoef(1))) if g.type()=='t_POL' else Q(str(g));L=f(a,b)
        if not (0<L<1 and sq(L) and sq(1-L)) or not b:continue
        v=2-b*b-L/(b*b)
        if not sq(v):continue
        for c in (1+sqrtq(v),1-sqrtq(v)):
            if f(c,a)!=L:continue
            h=1/sqrtq(L);t=h*sqrtq(1-L);values=[t]
            for i in a,b,c:
                X=(i*i/L-1)/t
                if not 1+t*X:break
                values.extend([X,(t-X)/(1+t*X)])
            if len(set(values))==7 and all(values):
                assert not certify(values);out.append(list(map(str,values)))
    return out
if __name__=='__main__':
    primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
    allow={p:residues(p) for p in primes};Path('exceptional_cycle_residues.json').write_text(json.dumps(allow)); print('residues',[(p,len(q)) for p,q in allow.items()],flush=True)
    import subprocess
    arg=str(int(sys.argv[1]));result=subprocess.run(['./exceptional_sieve',arg],input=''.join(str(p)+' '+str(len(q))+' '+' '.join(map(str,q))+'\n' for p,q in allow.items()),text=True,capture_output=True,check=True);print(result.stderr,flush=True)
    survivors=[tuple(map(int,l.split())) for l in result.stdout.splitlines()]; print('survivors',len(survivors),flush=True)
    for a,b in survivors:
        v=Q(a,b);out=check(v)
        if out:print('SEPTUPLE',out,flush=True)
    print('complete',arg,flush=True)
