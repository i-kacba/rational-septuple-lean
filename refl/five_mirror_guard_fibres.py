"""Reconstruct the six rational candidate components not removed by the base zero edge."""
import json
from functools import reduce
from itertools import combinations
from cypari2 import Pari
from five_mirror_components import REG, plane_factors


def main():
    p=Pari();p.default('nbthreads',1);p.allocatemem(100<<20,600<<20,silent=True)
    s=p.varlower('param')
    z=p.varhigher('last'); m=p.varhigher('middle')
    charts=[
        ((560,603,610),1,1+s-s**2,s),
        ((560,601,614),1,(1+s)**2,s),
        ((560,601,614),2,((1-s)/(1+s*s))**2,(1+s)/(1+s*s)),
        ((581,601,615),2,-2*s*s*(s+1)**2,s*s),
        ((581,601,615),3,s*s*(1+2*s-2*s*s),s*s),
        ((581,601,615),4,2*s*s*(s+1)**2/(1+s*s)**3,(s*(s+1)/(1+s*s))**2)]
    for key,i,A,B in charts:
        f=plane_factors(key)[i-1]
        assert p(str(f)).substvec(list(map(p,f.context().names())),[A,B])==0
        data=json.loads((REG/('mirror_'+'_'.join(map(str,key))+'.json')).read_text())
        def poly(text,names,at):
            g=p(text).substvec(list(map(p,names)),at).simplify()
            return g.numerator()
        if key[0]==560:
            U,V=A,B*B
            L=U*(1+2*B-B*B-U)
            names=('x','y','w'); at=[A,B,z]
        else:
            L,V=A,B
            names=(*data['projection'],data['middle_variable'],data['last_variable'])
            middle=[poly(t,names[:-1],[A,B,m]) for t in data['resultant_of']]
            M=reduce(p.gcd,middle)
            assert M.poldegree(m)==1
            U=-M.polcoef(0,m)/M.polcoef(1,m)
            at=[A,B,U,z]
        forms=[poly(t,names,at) for t in data['remaining']]
        G=reduce(p.gcd,forms)
        assert G
        # z is the final normalized spoke, and vanishing at a guard
        # generically removes the full source curve after localization.
        spokes=[p(1),U,L/U,V,L/V,z,L/z]
        guard=[('pole',z)]
        guard.extend((f'zero x{j}',u-L) for j,u in enumerate(spokes))
        for (j,u),(k,v) in combinations(enumerate(spokes),2):
            guard.extend([(f'collision {j},{k}',u-v),(f'zero edge {j},{k}',L*(1-L)+(u-L)*(v-L))])
        degree=int(G.poldegree(z)); reasons=[]
        for label,g in guard:
            while G.poldegree(z)>0:
                h=p.gcd(G,g.numerator())
                if h.poldegree(z)<=0:break
                reasons.append((label,int(h.poldegree(z))))
                G=(G/h).simplify()
        print(key,i,'last degree',degree,'removed',reasons,'ordinary generic degree',int(G.poldegree(z)),flush=True)
        assert G.poldegree(z)==0


if __name__=='__main__':main()
