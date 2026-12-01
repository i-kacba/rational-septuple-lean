"""Odd-order places above L=0 and L=1 and the physical sign cover."""
from mirror_planes import Pari, Path, json
from mirror_genus import Projection
import sys

def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    x,y,L=map(p,['u','y','L']);c=1+2*y-y*y;cache=Path(sys.argv[1]);seen={}
    for key,i,var,degs,m,g in [json.loads(s) for path in sys.argv[2:] for s in Path(path).read_text().splitlines()]:
        if var!='u' or m!=1 or not isinstance(g,int):continue
        f0=json.loads((cache/(key+'.json')).read_text())[i-1][0]
        if f0 in seen: print(key,i,'same',seen[f0],flush=True);continue
        seen[f0]=[key,i];f=p(f0.replace('**','^'));a,b=p(0),p(0)
        for j in range(int(f.poldegree(x)),-1,-1):a,b=c*a+b,f.polcoef(j,x)-L*a
        if not a: print(key,i,'mate-invariant',flush=True);continue
        F=b*b+c*a*b+L*a*a;pr=Projection(p,F,L,y);result=[]
        try:
            for s in (0,1,None):
                part=pr.profile(s);result.append(sum(n for e,n in part.items() if e%2))
            o,z,inf=result
            phys=2*g-1+(o+z)//2 if o+z else None
            print(key,i,g,result,phys,4*g-3+o+z+inf if o and z else None,flush=True)
        except (ArithmeticError,ValueError,TypeError) as err:print(key,i,g,result,str(err)[:110],flush=True)

if __name__=='__main__':main()
